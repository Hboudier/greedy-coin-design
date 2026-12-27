import CoinProof.DepthRealization

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- At the next depth, omit the zero terminal remainder in column d+1.
The first summand of the following mass is integral. -/
def nextArgument (c : ℕ → ℕ) (d j : ℕ) :=
  actualActive c (d+1) j * actualRatio c (j-d-1)

def deeperMass (c : ℕ → ℕ) (d k : ℕ) :=
  ∑ j ∈ Ico (d+2) (k+1), nextArgument c d j

private def truncatedActive (c : ℕ → ℕ) (d k j : ℕ) :=
  if d < j ∧ j ≤ k then actualActive c d j else 0

private theorem shared_prefix {c C : ℕ → ℕ} (h₀ : C 0=1) (hc : ∀ i, 0 < (C i:ℝ))
    {d k : ℕ} (hd : 1 ≤ d)
    (same : ∀ j, 1 ≤ j → j ≤ k → ∀ r, 1 ≤ r → r ≤ d →
      prescribedDigits C j r=prescribedDigits c j r)
    (ε : ℝ) (j : ℕ) (hj : j ≤ k) :
    normalizedCoinPrefix d (actualCoefficients c d ε) ε (truncatedActive C d k) j =
      (C j:ℝ)*ε^j := by
  have E : normalizedCoinPrefix d (actualCoefficients c d ε) ε (truncatedActive C d k) j =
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
      · rw [if_pos hl,if_pos hl,same j (by omega) hj _ (by omega) hl]
        by_cases h : d < j
        · simp only [truncatedActive,if_pos (And.intro h hj)]
        · simp [h]
      · simp only [if_neg hl,if_neg (show ¬(d < j ∧ i.val=j-d) by omega)]
  rw [E,actualCoefficients,actual_normalized_prefix C h₀ hc hd]

private theorem shared_mass {c C : ℕ → ℕ} (h₀ : C 0=1) (hc : ∀ i, 0 < (C i:ℝ))
    {d k : ℕ}
    (same : ∀ j, 1 ≤ j → j ≤ k → ∀ r, 1 ≤ r → r ≤ d+1 →
      prescribedDigits C j r=prescribedDigits c j r)
    {ε : ℝ} (he : ε ≠ 0) :
    normalizedPhaseMass (d+1) k (actualCoefficients c (d+1) ε) ε
      (truncatedActive C (d+1) k) / ε = deeperMass C d k := by
  rw [div_eq_iff he,normalizedPhaseMass,deeperMass,sum_mul]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hp := shared_prefix h₀ hc (show 1 ≤ d+1 by omega) same ε
  rw [normalizedCoinRatio,hp _ (by omega),hp _ (by omega),truncatedActive,
    if_pos (show d+1 < j ∧ j ≤ k by omega),nextArgument,actualRatio,
    show j-(d+1)=j-d-1 by omega]
  have ep : ε^(j-d-1)=ε^(j-d-1-1)*ε := by rw [← pow_succ]; congr 1; omega
  rw [ep]
  have hn := (hc (j-d-1-1)).ne'
  field_simp

/-- Reapply mass cancellation one row deeper. This avoids estimating the
change of the old active coordinates separately at order ε². -/
theorem deeper_mass_stability {α : Type*} (l : Filter α) (c C : α → ℕ → ℕ)
    (T : α → ℝ) {d k : ℕ} {D : ℝ} (ht : Tendsto T l atTop)
    (band : ∀ᶠ z in l, RatioBand (c z) (T z) D ∧ RatioBand (C z) (T z) D)
    (same : ∀ᶠ z in l, C z k=c z k ∧ ∀ j, 1 ≤ j → j ≤ k → ∀ r, 1 ≤ r → r ≤ d+1 →
      prescribedDigits (C z) j r=prescribedDigits (c z) j r)
    (near : ∀ j ∈ Ico (d+2) (k+1), (fun z =>
      actualPhase (C z) j (j-d-1)-actualPhase (c z) j (j-d-1)) =O[l] fun z => (T z)⁻¹) :
    (fun z => deeperMass (C z) d k-deeperMass (c z) d k) =O[l] fun z => (T z)⁻¹ := by
  let ε z := (T z)⁻¹
  let a z := actualCoefficients (c z) (d+1) (ε z)
  let x z := truncatedActive (C z) (d+1) k
  let y z := truncatedActive (c z) (d+1) k
  have hd : 1 ≤ d+1 := by omega
  have he : Tendsto ε l (nhds 0) := tendsto_inv_atTop_zero.comp ht
  have hn : ∀ᶠ z in l, ε z ≠ 0 := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with z hz
    exact inv_ne_zero hz.ne'
  have large := ht.eventually (eventually_ge_atTop 1)
  have A := band_interpolation_inputs l c T hd
    ((large.and band).mono fun _ h => ⟨h.1,h.2.1⟩)
  have B := band_interpolation_inputs l C T hd
    ((large.and band).mono fun _ h => ⟨h.1,h.2.2⟩)
  have pair (j : ℕ) : ClosePair l ε (fun z => x z j) (fun z => y z j) := by
    by_cases h : d+1 < j ∧ j ≤ k
    · simp only [x,y,truncatedActive,if_pos h,actualActive,show j-(d+1)=j-d-1 by omega]
      exact ⟨B.2.2.1 _ _ (by omega),A.2.2.1 _ _ (by omega),near j (mem_Ico.mpr (by omega))⟩
    · simp only [x,y,truncatedActive,if_neg h]
      exact ⟨isBigO_zero _ _,isBigO_zero _ _,by simp only [sub_self]; exact isBigO_zero _ _⟩
  apply (mass_endpoint_cancellation l hd ε ε a x y he hn A.1 pair k).congr' _
    Filter.EventuallyEq.rfl
  filter_upwards [band,same,hn] with z h s hε
  have self : ∀ j, 1 ≤ j → j ≤ k → ∀ r, 1 ≤ r → r ≤ d+1 →
      prescribedDigits (c z) j r=prescribedDigits (c z) j r := by intros; rfl
  dsimp only [a,x,y,endpointDiff]
  rw [shared_prefix h.2.unit h.2.pos hd s.2 _ k le_rfl,
    shared_prefix h.1.unit h.1.pos hd self _ k le_rfl,s.1,sub_self,zero_div,sub_zero,
    sub_div,shared_mass h.2.unit h.2.pos s.2 hε,shared_mass h.1.unit h.1.pos self hε]

private theorem indexed_half_phase (c : ℕ → ℕ) (d k : ℕ) :
    phaseHalfSum (d+1) (rowCoins c k) (c (k+1)) =
      ∑ j ∈ Ico (d+2) (k+2), P (actualPhase c j (j-d-2))/2 := by
  induction k with
  | zero =>
    rw [Ico_eq_empty_of_le (by omega : 0+2 ≤ d+2)]
    simp [phaseHalfSum,rowCoins]
  | succ k ih =>
    rw [rowCoins,phaseHalfSum,phaseHalf,ih]
    by_cases h : d+2 ≤ k+2
    · rw [sum_Ico_succ_top h, add_comm]
      congr 1
      unfold actualPhase
      rw [show k+1+1-(k+1+1-d-2)-1=d+1 by omega]
      rfl
    · rw [absent_layer (d+1) (rowCoins c k) _ _ (by rw [row_coins_length]; omega),
        Ico_eq_empty_of_le (by omega : k+2 ≤ d+2),
        Ico_eq_empty_of_le (by omega : k+1+2 ≤ d+2)]
      simp [P]

private theorem argument_split (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d j : ℕ} (hj : d+2 ≤ j) :
    nextArgument c d j = prescribedDigits c j (d+2)+actualPhase c j (j-d-2) := by
  have hn : actualRatio c (j-d-1) ≠ 0 := div_ne_zero (hc _).ne' (hc _).ne'
  have e := actual_fraction_step c h₀ hc j (j-d-2) (by omega)
  rw [show j-d-2+1=j-d-1 by omega,show j-(j-d-2)=d+2 by omega] at e
  rw [nextArgument,actualActive,show j-(d+1)=j-d-1 by omega]
  exact (eq_div_iff hn).mp e

theorem indexed_deeper_score (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d k : ℕ} (hk : d+3 ≤ k) :
    2*phaseHalfSum (d+1) (rowCoins c (k-1)) (c k) =
      ∑ j ∈ Ico (d+3) (k+1), periodicP (nextArgument c d j) := by
  have h := indexed_half_phase c d (k-1)
  rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at h
  have e : actualPhase c (d+2) (d+2-d-2)=0 := by
    rw [show d+2-d-2=0 by omega,actual_phase_remainder c h₀ _ _ (by omega),Nat.sub_zero]
    conv_lhs => lhs; rw [passedAmount,show d+2-(d+1)-1=0 by omega,h₀,Nat.mod_one]
    simp
  rw [h,sum_eq_sum_Ico_succ_bot (by omega : d+2 < k+1),e,show P 0=0 by simp [P],
    zero_div,zero_add,mul_sum]
  apply sum_congr rfl
  intro j hj
  have := (mem_Ico.mp hj).1
  rw [argument_split c h₀ hc (by omega),periodicP,prescribedDigits,add_comm,
    Int.fract_add_natCast,Int.fract_eq_self.mpr (actual_phase_unit h₀ hc (by omega))]
  ring

private theorem modular_sum_error (S : Finset ℕ) (u : ℕ → ℝ) (θ e : ℝ)
    (close : ∀ j ∈ S, ∃ z : ℤ, |u j-θ-z| ≤ e) :
    (∃ z : ℤ, |(∑ j ∈ S, u j)-S.card*θ-z| ≤ S.card*e) ∧
    |(∑ j ∈ S, periodicP (u j))-S.card*periodicP θ| ≤ S.card*e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨0,by simp⟩,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨⟨z,hz⟩,hs⟩ := ih (fun i hi => close i (mem_insert_of_mem hi))
    obtain ⟨w,hw⟩ := close j (mem_insert_self _ _)
    have hp := periodicP_abs_sub (u j) (θ+w)
    rw [show periodicP (θ+(w:ℝ))=periodicP θ by simp [periodicP,Int.fract_add_intCast],
      ← sub_sub] at hp
    rw [sum_insert hj,sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    refine ⟨⟨w+z,?_⟩,?_⟩
    · rw [Int.cast_add,show u j+(∑ i ∈ S,u i)-(S.card+1:ℝ)*θ-((w:ℝ)+z) =
        (u j-θ-w)+((∑ i ∈ S,u i)-S.card*θ-z) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hw hz).trans_eq (by ring))
    · rw [show periodicP (u j)+(∑ i ∈ S,periodicP (u i))-(S.card+1:ℝ)*periodicP θ =
        (periodicP (u j)-periodicP θ)+((∑ i ∈ S,periodicP (u i))-S.card*periodicP θ) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hp.trans hw) hs).trans_eq (by ring))

/-- A common target attains the optimal periodic score up to the change
of W and twice the total free rounding tolerance. The case s=1 uses an
empty free interval. -/
theorem aligned_score_error {c : ℕ → ℕ} (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d k : ℕ} (hk : d+3 ≤ k) {W θ e : ℝ}
    (target : ∃ J : ℤ, ((k-(d+2):ℕ):ℝ)*θ=W+J)
    (close : ∀ j ∈ Ico (d+3) k, ∃ z : ℤ, |nextArgument c d j-θ-z| ≤ e) :
    |2*phaseHalfSum (d+1) (rowCoins c (k-1)) (c k)-((k-(d+2):ℕ):ℝ)*periodicP θ| ≤
      |deeperMass c d k-W|+2*((k-(d+3):ℕ):ℝ)*e := by
  let S := Ico (d+3) k
  let u := nextArgument c d
  let n : ℝ := ↑(k-(d+3):ℕ)
  let s : ℝ := ↑(k-(d+2):ℕ)
  have size : s=n+1 := by
    unfold s n
    exact_mod_cast (show k-(d+2)=k-(d+3)+1 by omega)
  have first : ∃ I : ℤ, u (d+2)=I := by
    have h : actualPhase c (d+2) (d+2-d-2)=0 := by
      rw [show d+2-d-2=0 by omega,actual_phase_remainder c h₀ _ _ (by omega),Nat.sub_zero]
      conv_lhs => lhs; rw [passedAmount,show d+2-(d+1)-1=0 by omega,h₀,Nat.mod_one]
      simp
    rw [show u (d+2)=_ from argument_split c h₀ hc (d := d) (le_refl (d+2)),h,add_zero]
    exact ⟨↑(passedAmount c (d+2) (d+2-1)/c (d+2-(d+2)) : ℕ),by simp [prescribedDigits,h₀]⟩
  obtain ⟨I,hI⟩ := first
  obtain ⟨J,hJ⟩ := target
  change s*θ=W+J at hJ
  rw [size] at hJ
  have E : deeperMass c d k=I+(∑ j ∈ S, u j)+u k := by
    rw [deeperMass,sum_Ico_succ_top (show d+2 ≤ k by omega),
      sum_eq_sum_Ico_succ_bot (by omega : d+2 < k),← hI]
  have free := modular_sum_error S u θ e close
  simp only [S,Nat.card_Ico] at free
  obtain ⟨⟨K,hK⟩,hp⟩ := free
  change |(∑ j ∈ S,u j)-n*θ-K| ≤ n*e at hK
  let L : ℤ := -I-J-K
  have last : |u k-θ-L| ≤ |deeperMass c d k-W|+n*e := by
    have eq : u k-θ-L=(deeperMass c d k-W)-((∑ j ∈ S,u j)-n*θ-K) := by
      unfold L
      push_cast
      linarith only [E,hJ]
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add le_rfl hK)
  have lip := periodicP_abs_sub (u k) (θ+L)
  rw [show periodicP (θ+(L:ℝ))=periodicP θ by simp [periodicP,Int.fract_add_intCast],
    ← sub_sub] at lip
  rw [indexed_deeper_score c h₀ hc hk,sum_Ico_succ_top hk]
  change |(∑ j ∈ S,periodicP (u j))+periodicP (u k)-s*periodicP θ| ≤
    |deeperMass c d k-W|+2*n*e
  rw [size,show (∑ j ∈ S,periodicP (u j))+periodicP (u k)-(n+1)*periodicP θ =
    ((∑ j ∈ S,periodicP (u j))-n*periodicP θ)+(periodicP (u k)-periodicP θ) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hp (lip.trans last)).trans_eq (by unfold n; ring))

end Coins
