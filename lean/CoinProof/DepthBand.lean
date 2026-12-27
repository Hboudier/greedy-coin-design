import CoinProof.DepthCoinHessian

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- An indexed system on the ratio band. Entries beyond the endpoint are
only padding for the infinite-index triangular recursions. -/
structure RatioBand (c : ℕ → ℕ) (T D : ℝ) : Prop where
  unit : c 0 = 1
  pos : ∀ i, 0 < (c i : ℝ)
  band : ∀ j, 1 ≤ j → Band T D (actualRatio c j)

private theorem row_band (c : ℕ → ℕ) (h₀ : c 0 = 1) {T D : ℝ} (k : ℕ)
    (b : All (Band T D) (rowCoins c k) (c (k+1))) (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k+1) :
    Band T D (actualRatio c j) := by
  induction k with
  | zero =>
    have : j = 1 := by omega
    simpa [this,actualRatio,h₀,rowCoins,All] using b
  | succ k ih =>
    rw [rowCoins,All] at b
    by_cases h : j=k+2
    · subst j
      exact b.1
    exact ih b.2 (by omega)

/-- Convert a list on the band to genuine indexed coordinates. Padding by
the integer scale keeps the ratio estimate valid at every unused index. -/
theorem valid_banded_coordinates {cs : List ℕ} {n T : ℕ} {D : ℝ}
    (ht : 1 ≤ T) (hD : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) :
    ∃ c : ℕ → ℕ, RatioBand c T D ∧ rowCoins c cs.length=cs ∧ c (cs.length+1)=n := by
  obtain ⟨a,h₀,ha,hr,he⟩ := valid_row_coordinates v
  let k := cs.length+1
  let c (i : ℕ) := if i ≤ k then a i else n*T^(i-k)
  have hc (i : ℕ) (h : i ≤ k) : c i=a i := if_pos h
  have hn : c k=n := (hc k le_rfl).trans he
  have hp (i : ℕ) : 0 < (c i : ℝ) := by
    have H := vp v
    have ht' : 0 < T := ht
    dsimp only [c]
    split
    · exact ha i
    · push_cast
      positivity
  have H (j : ℕ) (hj : j ≤ k) : rowCoins c j=rowCoins a j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [rowCoins,rowCoins,hc _ hj,ih (by omega)]
  refine ⟨c,⟨(hc _ (Nat.zero_le _)).trans h₀,hp,?_⟩,(H _ (Nat.le_succ _)).trans hr,hn⟩
  intro j hj
  by_cases h : j ≤ k
  · rw [actualRatio,hc _ h,hc _ (by omega)]
    exact row_band a h₀ cs.length (by rwa [hr,he]) j hj h
  have ht' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from ht)
  have step : c j = T*c (j-1) := by
    have ext (i : ℕ) (hi : k ≤ i) : c i=n*T^(i-k) := by
      rcases hi.eq_or_lt with rfl|h'
      · rw [hn,Nat.sub_self,pow_zero,mul_one]
      · exact if_neg (by omega)
    rw [ext j (by omega),ext (j-1) (by omega),show j-k=j-1-k+1 by omega,pow_succ]
    ring
  have E : actualRatio c j=T := by
    rw [actualRatio,step,Nat.cast_mul,mul_div_cancel_right₀ _ (hp _).ne']
  rw [E,Band,sub_self,abs_zero]
  exact ⟨by linarith,by linarith,hD⟩

theorem actual_phase_unit {c : ℕ → ℕ} (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {j i : ℕ} (hi : i < j) : 0 ≤ actualPhase c j i ∧ actualPhase c j i < 1 := by
  rw [actual_phase_remainder c h₀ j i hi]
  have h : passedAmount c j (j-i) < c i := by
    rw [show j-i=j-(i+1)+1 by omega,passedAmount,show j-(j-(i+1))-1=i by omega]
    exact Nat.mod_lt _ (by exact_mod_cast hc i)
  exact ⟨by positivity,(div_lt_one (hc i)).mpr (by exact_mod_cast h)⟩

/-- The nonterminal digit is a quotient of a remainder, and the leading
digit is within one of the corresponding ratio. The bound also covers the
zero and padded indices in descendingDigits. -/
theorem greedy_digit_bounds {c : ℕ → ℕ} {T D : ℝ} (H : RatioBand c T D)
    (ht : 1 ≤ T) (j r : ℕ) :
    0 ≤ prescribedDigits c j r ∧ prescribedDigits c j r ≤ 2*T := by
  refine ⟨by unfold prescribedDigits; positivity,?_⟩
  cases r with
  | zero =>
    have hc : 0 < c j := by exact_mod_cast H.pos j
    simp only [prescribedDigits,Nat.sub_zero,passedAmount,Nat.div_self hc,Nat.cast_one]
    linarith
  | succ r =>
    by_cases hr : r < j
    · have h : passedAmount c j r ≤ c (j-r) := by
        cases r with
        | zero => exact le_rfl
        | succ r =>
          rw [passedAmount, Nat.sub_succ]
          exact (Nat.mod_lt _ (show 0 < c (j-r-1) by exact_mod_cast H.pos _)).le
      have hb := (H.band (j-r) (by omega)).2.1
      rw [actualRatio] at hb
      unfold prescribedDigits
      rw [Nat.add_sub_cancel,show j-(r+1)=j-r-1 by omega]
      have h' := (frac_eq (H.pos (j-r-1)) (passedAmount c j r)).symm
      have hn := (frac_mem (H.pos (j-r-1)) (passedAmount c j r)).1
      have hl := div_le_div_of_nonneg_right (show (passedAmount c j r:ℝ) ≤ c (j-r)
        by exact_mod_cast h) (H.pos (j-r-1)).le
      linarith only [h',hn,hl,hb]
    · have h : passedAmount c j r ≤ 1 := by
        cases r with
        | zero =>
          rw [show j=0 by omega,passedAmount,H.unit]
        | succ r =>
          rw [passedAmount,show j-r-1=0 by omega,H.unit,Nat.mod_one]
          omega
      simp only [prescribedDigits,Nat.add_sub_cancel,show j-(r+1)=0 by omega,H.unit,Nat.div_one]
      have h' : (passedAmount c j r:ℝ) ≤ 1 := by exact_mod_cast h
      linarith

theorem greedy_top_error {c : ℕ → ℕ} {T D : ℝ} (H : RatioBand c T D)
    {j : ℕ} (hj : 1 ≤ j) : |prescribedDigits c j 1-T| ≤ D+1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (H.band j hj).2.2
  have h := actual_ratio_split c H.pos j hj
  obtain ⟨hf,hf'⟩ := actual_phase_unit H.unit H.pos (show j-1 < j by omega)
  change |actualTop c j-T| ≤ D+1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Convert the coherence of the optimizer's earlier fractions into
coherence of the common, frozen digits. This estimate uses no smoothness. -/
theorem greedy_digit_center {c : ℕ → ℕ} {T D : ℝ} (H : RatioBand c T D)
    {p r : ℕ} (hr : 1 ≤ r) (hp : r < p) :
    |prescribedDigits c p (r+1) - T*actualPhase c p (p-r)| ≤ D+1 := by
  let i := p-r-1
  have hi : i+1=p-r := by unfold i; omega
  have hi' : i+1 < p := by omega
  have eq := actual_fraction_step c H.unit H.pos p i hi'
  have hn : 0 < actualRatio c (i+1) := div_pos (H.pos _) (H.pos _)
  rw [eq_div_iff hn.ne',show p-i=r+1 by omega] at eq
  have h := H.band (i+1) (by omega)
  obtain ⟨hl,hu⟩ := actual_phase_unit H.unit H.pos hi'
  obtain ⟨hl',hu'⟩ := actual_phase_unit H.unit H.pos (show i < p by omega)
  rw [← hi,show prescribedDigits c p (r+1)-T*actualPhase c p (i+1) =
    (actualRatio c (i+1)-T)*actualPhase c p (i+1)-actualPhase c p i by linarith only [eq]]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hl,abs_of_nonneg hl']
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu.le).trans h.2.2) hu'.le

/-- All the discrete input bounds for differentiating B follow from the
ratio band. The scale and greedy system may vary over an arbitrary filter. -/
theorem band_interpolation_inputs {α : Type*} (l : Filter α) (c : α → ℕ → ℕ)
    (T : α → ℝ) {D : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (H : ∀ᶠ z in l, 1 ≤ T z ∧ RatioBand (c z) (T z) D) :
    (∀ j i, i < j → (fun z => actualCoefficients (c z) d (T z)⁻¹ j i-
      (if i+1=j then 1 else 0)) =O[l] fun z => (T z)⁻¹) ∧
    (∀ j r, (fun z => descendingDigits (c z) d j (T z)⁻¹ r) =O[l] fun _ => (1:ℝ)) ∧
    (∀ j i, i < j → (fun z => actualPhase (c z) j i) =O[l] fun _ => (1:ℝ)) ∧
    (∀ p r, 1 ≤ r → r < p →
      (fun z => prescribedDigits (c z) p (r+1)*(T z)⁻¹-actualPhase (c z) p (p-r))
        =O[l] fun z => (T z)⁻¹) := by
  let ε z := (T z)⁻¹
  have small : ∀ᶠ z in l, |ε z| ≤ 1 := by
    filter_upwards [H] with z h
    simpa [ε,abs_of_pos (show 0 < T z by linarith [h.1])] using
      inv_le_one_of_one_le₀ h.1
  have dig (j r : ℕ) :
      (fun z => prescribedDigits (c z) j r * ε z) =O[l] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 2
    filter_upwards [H] with z h
    have ht : 0 < T z := by linarith [h.1]
    obtain ⟨hl,hu⟩ := greedy_digit_bounds h.2 h.1 j r
    simp only [ε,Real.norm_eq_abs,← div_eq_mul_inv,abs_of_nonneg (div_nonneg hl ht.le),
      abs_one,mul_one,div_le_iff₀ ht]
    exact hu
  refine ⟨?_,fun j r => dig j (d-r),?_,?_⟩
  · intro j i hi
    by_cases h : i+1=j
    · simp only [actualCoefficients,scaledDigitCoefficient,show j-i=1 by omega,
        if_pos hd,if_pos h,pow_one]
      apply IsBigO.of_bound (D+1)
      filter_upwards [H] with z hz
      have ht : 0 < T z := by linarith [hz.1]
      rw [Real.norm_eq_abs,Real.norm_eq_abs,
        show prescribedDigits (c z) j 1*(T z)⁻¹-1 =
          (prescribedDigits (c z) j 1-T z)*(T z)⁻¹ by rw [sub_mul,mul_inv_cancel₀ ht.ne'],
        abs_mul]
      exact mul_le_mul_of_nonneg_right (greedy_top_error hz.2 (by omega)) (abs_nonneg _)
    · by_cases hr : j-i ≤ d
      · have hk := (dig j (j-i)).mul (small_power l ε small (show 0 < j-i-1 by omega))
        have eq (z : α) : ε z^(j-i) = ε z*ε z^(j-i-1) := by
          conv_lhs => rw [show j-i=1+(j-i-1) by omega,pow_add,pow_one]
        change (fun z => actualCoefficients (c z) d (ε z) j i-
          (if i+1=j then 1 else 0)) =O[l] ε
        simpa only [actualCoefficients,scaledDigitCoefficient,if_pos hr,if_neg h,
          sub_zero,eq,mul_assoc,one_mul] using hk
      · simpa only [actualCoefficients,scaledDigitCoefficient,if_neg hr,if_neg h,sub_zero]
          using isBigO_zero ε l
  · intro j i hi
    apply IsBigO.of_bound 1
    filter_upwards [H] with z hz
    obtain ⟨hl,hu⟩ := actual_phase_unit hz.2.unit hz.2.pos hi
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl,abs_one,one_mul] using hu.le
  · intro p r hr hp
    apply IsBigO.of_bound (D+1)
    filter_upwards [H] with z hz
    have ht : 0 < T z := by linarith [hz.1]
    have eq (a b : ℝ) : a*(T z)⁻¹-b=(a-T z*b)*(T z)⁻¹ := by field_simp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,eq,abs_mul]
    exact mul_le_mul_of_nonneg_right (greedy_digit_center hz.2 hr hp) (abs_nonneg _)

/-- The diagonal and coordinate paths through nonnegative fractions have
no singular denominators, even when some active fractions are zero. -/
theorem band_prefix_pos {c : ℕ → ℕ} {T D : ℝ} (H : RatioBand c T D)
    (ht : 2 ≤ T) {d : ℕ} (hd : 1 ≤ d) {x : ℕ → ℝ} (hx : ∀ j, d < j → 0 ≤ x j)
    (j : ℕ) : 0 < normalizedCoinPrefix d (actualCoefficients c d T⁻¹) T⁻¹ x j := by
  have he : 0 < T⁻¹ := inv_pos.mpr (by linarith)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    unfold normalizedCoinPrefix
    rw [triangularSolve]
    by_cases hj : j=0
    · subst j
      rw [Fintype.sum_empty,add_zero]
      exact one_pos
    have hj' : 1 ≤ j := by omega
    have eq : (if j=0 then (1:ℝ) else 0)=0 := if_neg hj
    change 0 < (if j=0 then (1:ℝ) else 0) + _
    rw [eq,zero_add]
    have active (i : ℕ) :
        0 ≤ if d < j ∧ i=j-d then (T⁻¹)^d*x j else 0 := by
      split
      · next h => exact mul_nonneg (pow_nonneg he.le _) (hx j h.1)
      · exact le_rfl
    apply sum_pos'
    · intro i _
      apply mul_nonneg _ (ih _ i.isLt).le
      refine add_nonneg ?_ (active _)
      unfold actualCoefficients scaledDigitCoefficient
      split
      · exact mul_nonneg (greedy_digit_bounds H (by linarith) j _).1 (pow_nonneg he.le _)
      · exact le_rfl
    · let i : Fin j := ⟨j-1,by omega⟩
      refine ⟨i,mem_univ _,mul_pos ?_ (ih _ i.isLt)⟩
      apply add_pos_of_pos_of_nonneg _ (active _)
      have hr := (H.band j hj').1
      rw [actual_ratio_split c H.pos j hj'] at hr
      have hf := (actual_phase_unit H.unit H.pos i.isLt).2
      have hp : 0 < actualTop c j := by
        change actualPhase c j (j-1) < 1 at hf
        linarith
      simp only [actualCoefficients,scaledDigitCoefficient,show j-i.val=1 by dsimp [i]; omega,
        if_pos hd,pow_one]
      exact mul_pos hp he

/-- Uniform smooth bounds at one depth. The only inter-row hypothesis is
coherence of the actual earlier phases in the active columns. The common
shift uses the optimizer's endpoint phases and is independent of x. -/
theorem band_cost_estimates {α : Type*} (l : Filter α) (c : α → ℕ → ℕ)
    (T : α → ℝ) (x : α → ℕ → ℝ) {D : ℝ} {d k : ℕ} (hd : 1 ≤ d) (hk : d < k)
    (he : Tendsto (fun z => (T z)⁻¹) l (nhds 0))
    (H : ∀ᶠ z in l, 1 ≤ T z ∧ RatioBand (c z) (T z) D)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ))
    (coherent : ∀ p ∈ Ioc d k, ∀ r ∈ Ico 1 d,
      (fun z => actualPhase (c z) p (p-r)-actualPhase (c z) k (k-r)) =O[l] fun z => (T z)⁻¹) :
    let γ := fun z => commonShift d (fun r => actualPhase (c z) k (k-r))
    (γ =O[l] fun _ => (1:ℝ)) ∧
    ∀ p ∈ Ioc d k,
      ((fun z => coinGradient (c z) d k (T z)⁻¹ (x z) p-(x z p+γ z)) =O[l]
        fun z => (T z)⁻¹) ∧
      ∀ q ∈ Ioc d k, (fun z => coinHessian (c z) d k (T z)⁻¹ (x z) p q-
        (if p=q then 1 else 0)) =O[l] fun z => (T z)⁻¹ := by
  obtain ⟨ha,hD,hf,hc⟩ := band_interpolation_inputs l c T hd H
  refine ⟨common_shift_bound l d _ ?_,?_⟩
  · intro r hr
    have := (mem_Ico.mp hr).1
    exact hf _ _ (by omega)
  intro p hp
  obtain ⟨hp',hpk⟩ := mem_Ioc.mp hp
  constructor
  · apply coin_gradient_estimate l c _ x (fun z r => actualPhase (c z) k (k-r)) hd hp' hpk
      he ha hD hx (fun j i hi _ _ => hf j i hi)
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
    simpa only [sub_add_sub_cancel] using (hc p r hr₁ (by omega)).add (coherent p hp r hr)
  · intro q hq
    exact coin_hessian_estimate l c _ x hd hp' (mem_Ioc.mp hq).1 hpk he ha hD hx
      (fun j i hi _ _ => hf j i hi)

end Coins
