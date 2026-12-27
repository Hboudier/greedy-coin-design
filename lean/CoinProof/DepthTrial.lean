import CoinProof.DepthRoom
import CoinProof.DepthDiagonal

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- The trial point uses the actual free fractions and the target φ in
the last column. C k is still the required endpoint. In particular no
division test on C k is used here. -/
def trialPoint (d k : ℕ) (C : ℕ → ℕ) (q : ℕ → ℕ → ℕ) (b φ : ℝ) (j : ℕ) :=
  if d < j ∧ j ≤ k then
    if j=k then ((q k d:ℝ)+φ)/actualRatio C (k-d) else actualActive C d j
  else b

/-- Facts available immediately after building the free columns and
assigning C k = c k. The last column need not yet have valid digits. -/
structure TrialRow (c C : ℕ → ℕ) (d k : ℕ) (q : ℕ → ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < (C i:ℝ)
  fixed : ∀ i ≤ d, C i=c i
  endpoint : C k=c k
  old : ∀ j, d < j → j ≤ k → ∀ i < d, (q j i:ℝ)=prescribedDigits c j (i+1)
  free : ∀ j, d < j → j < k → ∀ i < d+1, prescribedDigits C j (i+1)=(q j i:ℝ)

section
variable {c C : ℕ → ℕ} {d k : ℕ} {q : ℕ → ℕ → ℕ}
    (H : TrialRow c C d k q)

include H in
theorem trial_old_digits {j : ℕ} (hj : j < k) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ d) :
    prescribedDigits C j r=prescribedDigits c j r := by
  by_cases h : j ≤ d
  · unfold prescribedDigits
    rw [passed_prefix_eq (fun i (hi : i ≤ j) => H.fixed i (by omega)),H.fixed _ (by omega)]
  · simpa only [Nat.sub_add_cancel hr] using
      (H.free j (by omega) hj (r-1) (by omega)).trans (H.old j (by omega) hj.le (r-1) (by omega))

include H in
theorem trial_prefix (h₀ : c 0=1) (hd : 1 ≤ d) (ε b φ : ℝ) {j : ℕ} (hj : j < k) :
    normalizedCoinPrefix d (actualCoefficients c d ε) ε (trialPoint d k C q b φ) j =
      (C j:ℝ)*ε^j := by
  have E : normalizedCoinPrefix d (actualCoefficients c d ε) ε (trialPoint d k C q b φ) j =
      normalizedCoinPrefix d (actualCoefficients C d ε) ε (actualActive C d) j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      unfold normalizedCoinPrefix at *
      rw [triangularSolve.eq_1 (depthCoefficient d (actualCoefficients c d ε) _ _) _ j,
        triangularSolve.eq_1 (depthCoefficient d (actualCoefficients C d ε) _ _) _ j]
      congr 1
      apply sum_congr rfl
      intro i _
      have hi := i.isLt
      rw [ih i hi (by omega)]
      congr 1
      unfold depthCoefficient actualCoefficients scaledDigitCoefficient
      by_cases hl : j-i.val ≤ d
      · rw [if_pos hl,if_pos hl,trial_old_digits H hj (by omega) hl]
        by_cases h : d < j
        · simp only [trialPoint,if_pos (And.intro h hj.le),if_neg hj.ne]
        · simp [h]
      · simp only [if_neg hl,if_neg (show ¬(d < j ∧ i.val=j-d) by omega)]
  rw [E,actualCoefficients,actual_normalized_prefix C ((H.fixed 0 (Nat.zero_le _)).trans h₀) H.pos hd]

private theorem weighted_suffix (hdk : d < k) (ε : ℝ)
    (old : ∀ i < d, (q k i:ℝ)=prescribedDigits c k (i+1)) :
    (∑ i : Fin k, actualCoefficients c d ε k i*((C i:ℝ)*ε^i.val)) =
    (suffixAmount C (q k) k d 0 0:ℝ)*ε^k := by
  simp only [suffixAmount,zero_add,Nat.cast_sum,Nat.cast_mul,sum_mul]
  unfold actualCoefficients scaledDigitCoefficient
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun i _ => k-i.val-1) ?_ ?_ ?_ ?_
  · intro i hi
    have := (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨Nat.zero_le _,by dsimp only; have := i.isLt; omega⟩
  · intro i _ j _ he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp only at he
    omega
  · intro r hr
    have := (mem_Ico.mp hr).2
    refine ⟨⟨k-r-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;> dsimp only <;> omega
  · intro i hi
    have := (mem_filter.mp hi).2
    have h := i.isLt
    dsimp only
    rw [old _ (by omega),show k-i.val-1+1=k-i.val by omega,
      show k-(k-i.val-1)-1=i.val by omega]
    have eq : ε^(k-i.val)*ε^i.val=ε^k := by rw [← pow_add]; congr 1; omega
    rw [← eq]
    ring

include H in
theorem trial_endpoint (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    (hd : 1 ≤ d) (hk : d < k) {ε : ℝ} (he : ε ≠ 0) (b φ : ℝ) :
    endpointDiff d (actualCoefficients c d ε) ε (trialPoint d k C q b φ) (actualActive c d) k =
      ε*((C (k-d-1):ℝ)*ε^(k-d-1))*(φ-provisionalPhase C (q k) k d) := by
  let x := trialPoint d k C q b φ
  let a := actualCoefficients c d ε
  have eval : normalizedCoinPrefix d a ε x k =
      ((suffixAmount C (q k) k (d+1) 0 0:ℝ)+φ*C (k-d-1))*ε^k := by
    unfold normalizedCoinPrefix
    rw [triangularSolve]
    change (if k=0 then (1:ℝ) else 0)+
      (∑ i : Fin k, depthCoefficient d a ε x k i*normalizedCoinPrefix d a ε x i) = _
    rw [if_neg (show k ≠ 0 by omega),zero_add]
    have eq (i : Fin k) : normalizedCoinPrefix d a ε x i = (C i:ℝ)*ε^i.val :=
      trial_prefix H h₀ hd ε b φ i.isLt
    simp only [eq,depthCoefficient,add_mul,sum_add_distrib]
    rw [weighted_suffix hk ε (H.old k hk le_rfl)]
    let t : Fin k := ⟨k-d,by omega⟩
    rw [sum_eq_single t]
    · have hq : (suffixAmount C (q k) k (d+1) 0 0:ℝ) =
          (suffixAmount C (q k) k d 0 0:ℝ)+(q k d:ℝ)*C (k-d-1) := by
        simp [suffixAmount,sum_range_succ]
      have hp := (H.pos (k-d)).ne'
      have hp' := (H.pos (k-d-1)).ne'
      have ep : ε^k=ε^d*ε^(k-d) := by rw [← pow_add]; congr 1; omega
      simp only [t,hk,and_self,x,trialPoint,le_refl,
        if_true,actualRatio,hq,ep]
      field_simp
      ring
    · intro i _ hi
      rw [if_neg (show ¬(d < k ∧ i.val=k-d) from fun e => hi (Fin.ext e.2)),zero_mul]
    · simp
  unfold endpointDiff
  rw [eval,actualCoefficients,actual_normalized_prefix c h₀ hc hd,← H.endpoint,provisionalPhase]
  have ep : ε^k=ε^d*ε^(k-d-1)*ε := by rw [← pow_add,← pow_succ]; congr 1; omega
  rw [ep]
  have hp := (H.pos (k-d-1)).ne'
  field_simp
  ring

end

def trialPhase (d k : ℕ) (C : ℕ → ℕ) (φ : ℝ) (j : ℕ) :=
  if j=k then φ else actualPhase C j (j-d-1)

section
variable {c C : ℕ → ℕ} {d k : ℕ} {q : ℕ → ℕ → ℕ} (H : TrialRow c C d k q)

include H in
theorem trial_coordinate (h₀ : c 0=1) (hd : 1 ≤ d) (b φ : ℝ)
    {j : ℕ} (hj : d < j) (hj' : j ≤ k) :
    trialPoint d k C q b φ j*actualRatio C (j-d) = (q j d:ℝ)+trialPhase d k C φ j := by
  have hn : actualRatio C (j-d) ≠ 0 := div_ne_zero (H.pos _).ne' (H.pos _).ne'
  simp only [trialPoint,trialPhase,if_pos (And.intro hj hj')]
  by_cases h : j=k
  · subst j; rw [if_pos rfl,if_pos rfl,div_mul_cancel₀ _ hn]
  rw [if_neg h,if_neg h,actualActive]
  have e := actual_fraction_step C ((H.fixed 0 (Nat.zero_le _)).trans h₀) H.pos
    j (j-d-1) (by omega)
  rw [show j-d-1+1=j-d by omega,show j-(j-d-1)=d+1 by omega,
    H.free j hj (lt_of_le_of_ne hj' h) d (by omega)] at e
  exact (eq_div_iff hn).mp e

include H in
theorem trial_mass (h₀ : c 0=1) (hd : 1 ≤ d) {ε : ℝ} (he : ε ≠ 0) (b φ : ℝ) :
    normalizedPhaseMass d k (actualCoefficients c d ε) ε (trialPoint d k C q b φ)/ε =
      (∑ j ∈ Ico (d+1) (k+1), (q j d:ℝ))+
      ∑ j ∈ Ico (d+1) (k+1), trialPhase d k C φ j := by
  rw [div_eq_iff he,← sum_add_distrib,sum_mul,normalizedPhaseMass]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  rw [normalizedCoinRatio,trial_prefix H h₀ hd _ _ _ (by omega),
    trial_prefix H h₀ hd _ _ _ (by omega),← trial_coordinate H h₀ hd b φ hl (by omega)]
  have ep : ε^(j-d)=ε^(j-d-1)*ε := by rw [← pow_succ]; congr 1; omega
  rw [ep,actualRatio]
  have hn := (H.pos (j-d-1)).ne'
  field_simp

include H in
theorem trial_ratio_bound {D T : ℝ} (band : RatioBand c T D) (hd : 1 ≤ d)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i < k) : |actualRatio C i-T| ≤ D+2 := by
  have top := abs_le.mp (greedy_top_error band hi)
  rw [← trial_old_digits H hi' (le_refl 1) hd] at top
  change -(D+1) ≤ actualTop C i-T ∧ actualTop C i-T ≤ D+1 at top
  have h := actual_phase_unit ((H.fixed 0 (Nat.zero_le _)).trans band.unit) H.pos
    (show i-1 < i by omega)
  rw [actual_ratio_split C H.pos i hi]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include H in
theorem trial_point_bound {D T M b φ : ℝ} (band : RatioBand c T D) (hd : 1 ≤ d)
    (ht : 2*(D+2) ≤ T) (hD : 0 ≤ D) (hb : 0 ≤ b ∧ b ≤ 1) (hφ : 0 ≤ φ ∧ φ ≤ 1)
    (hM : 0 ≤ M) (near : ∀ j, d < j → j ≤ k → |(q j d:ℝ)-b*T| ≤ M)
    (j : ℕ) : |trialPoint d k C q b φ j-b| ≤ (2*(M+D+3))*T⁻¹ := by
  have hp : 0 < T := by linarith
  by_cases hj : d < j ∧ j ≤ k
  · have R := trial_ratio_bound H band hd (show 1 ≤ j-d by omega) (by omega)
    have hR : T/2 ≤ actualRatio C (j-d) := by linarith [(abs_le.mp R).1]
    have hU : |trialPhase d k C φ j| ≤ 1 := by
      unfold trialPhase
      split
      · rw [abs_of_nonneg hφ.1]; exact hφ.2
      · have f := actual_phase_unit ((H.fixed _ (Nat.zero_le _)).trans band.unit) H.pos
          (show j-d-1 < j by omega)
        rw [abs_of_nonneg f.1]; exact f.2.le
    have err := mul_le_mul_of_nonneg_left R hb.1
    have err' := mul_le_of_le_one_left (show 0 ≤ D+2 by linarith) hb.2
    have h := abs_le.mp (near j hj.1 hj.2)
    have e := trial_coordinate H band.unit hd b φ hj.1 hj.2
    let x := trialPoint d k C q b φ j
    have eq : |x-b| * actualRatio C (j-d) ≤ M+D+3 := by
      rw [← abs_of_nonneg (show 0 ≤ actualRatio C (j-d) by linarith),← abs_mul]
      unfold x
      have rr := abs_le.mp (show |b*(actualRatio C (j-d)-T)| ≤ D+2 by
        rw [abs_mul,abs_of_nonneg hb.1]; exact err.trans err')
      have hu := abs_le.mp hU
      exact abs_le.mpr ⟨by linarith only [e,h,rr,hu],by linarith only [e,h,rr,hu]⟩
    rw [← div_eq_mul_inv,le_div_iff₀ hp]
    change |x-b| * T ≤ _
    linarith only [eq,mul_le_mul_of_nonneg_left hR (abs_nonneg (x-b))]
  · rw [trialPoint,if_neg hj,sub_self,abs_zero]
    positivity

end
/-- The trial mass differs from the target exactly by the errors at the
free nonterminal positions. The integral first column contributes zero. -/
theorem trial_mass_error {c C : ℕ → ℕ} {d k : ℕ} {q : ℕ → ℕ → ℕ}
    (H : TrialRow c C d k q) (h₀ : c 0=1) (hd : 1 ≤ d) (hk : d+3 ≤ k)
    {ε : ℝ} (he : ε ≠ 0) (b φ A : ℝ)
    (target : A=(∑ j ∈ Ico (d+1) (k+1), (q j d:ℝ))+((k-(d+1):ℕ):ℝ)*φ) :
    normalizedPhaseMass d k (actualCoefficients c d ε) ε (trialPoint d k C q b φ)/ε-A =
      ∑ j ∈ Ico (d+2) k, (actualPhase C j (j-d-1)-φ) := by
  have base : C 0=1 := (H.fixed 0 (Nat.zero_le _)).trans h₀
  have first : trialPhase d k C φ (d+1)=0 := by
    rw [trialPhase,if_neg (by omega),show d+1-d-1=0 by omega,
      actual_phase_remainder C base _ _ (by omega),Nat.sub_zero]
    conv_lhs => lhs; rw [passedAmount,show d+1-d-1=0 by omega,base,Nat.mod_one]
    simp
  have eq : (∑ j ∈ Ico (d+2) k, trialPhase d k C φ j) =
      ∑ j ∈ Ico (d+2) k, actualPhase C j (j-d-1) := by
    apply sum_congr rfl
    intro j hj
    exact if_neg (mem_Ico.mp hj).2.ne
  have count : ((k-(d+1):ℕ):ℝ)=((k-(d+2):ℕ):ℝ)+1 := by
    exact_mod_cast (show k-(d+1)=k-(d+2)+1 by omega)
  rw [trial_mass H h₀ hd he, target,add_sub_add_left_eq_sub,
    sum_eq_sum_Ico_succ_bot (by omega : d+1 < k+1),first,
    sum_Ico_succ_top (by omega : d+2 ≤ k),eq,trialPhase,if_pos rfl,
    sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,count]
  ring

/-- The optimizer-based diagonal expression uses the correct endpoint. -/
theorem actual_diagonal_residual {c : ℕ → ℕ} (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (ε b : ℝ) :
    diagonalResidual d k (actualCoefficients c d ε) ε (actualActive c d) b =
      (normalizedCoinPrefix d (actualCoefficients c d ε) ε (fun _ => b) k-
        c k*ε^k)/ε^d := by
  rw [diagonalResidual,endpointDiff,actualCoefficients,actual_normalized_prefix c h₀ hc hd]

end Coins
