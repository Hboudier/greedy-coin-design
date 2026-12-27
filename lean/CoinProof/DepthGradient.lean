import CoinProof.DepthDigits

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

def interpolatedPhasePartial (c : ℕ → ℕ) (d : ℕ) (ε : ℝ) (x : ℕ → ℝ) (p j i : ℕ) :=
  if d < j ∧ i < j ∧ j-i ≤ d then
    activeFractionPartial d j (actualCoefficients c d ε) ε (descendingDigits c d j ε)
      x p (d-(j-i))
  else 0

def coinGradient (c : ℕ → ℕ) (d k : ℕ) (ε : ℝ) (x : ℕ → ℝ) (p : ℕ) :=
  let a := actualCoefficients c d ε
  smoothCostPartial d k ε (fun j i => quadraticWeight d a ε x i j)
    (fun j i => prefixWeight d a ε x i j) (interpolatedPhase c d ε x)
    (interpolatedPhasePartial c d ε x p) (fun j i => weightPartial d a ε x p i j)
    (fun j i => quadraticWeightPartial d a ε x p i j)

theorem interpolated_phase_derivative (c : ℕ → ℕ) {d p : ℕ} (hd : 1 ≤ d) (hp : d < p)
    (ε : ℝ) (x : ℕ → ℝ)
    (hs : ∀ i, normalizedCoinPrefix d (actualCoefficients c d ε) ε x i ≠ 0) (j i : ℕ) :
    HasDerivAt (fun z => interpolatedPhase c d ε (Function.update x p z) j i)
      (ε^(d-(j-i))*interpolatedPhasePartial c d ε x p j i) (x p) := by
  by_cases H : d < j ∧ i < j ∧ j-i ≤ d
  · simp only [interpolatedPhase,interpolatedPhasePartial,if_pos H]
    apply active_fraction_derivative hd hp (Nat.sub_le _ _) _ _ _ _ (fun t _ => hs _)
    intro t _
    exact div_ne_zero (hs _) (hs _)
  · simpa only [interpolatedPhase,interpolatedPhasePartial,if_neg H,mul_zero] using
      hasDerivAt_const (x p) (actualPhase c j i)

theorem coin_interpolant_derivative (c : ℕ → ℕ) {d p : ℕ} (hd : 1 ≤ d) (hp : d < p)
    (k : ℕ) {ε : ℝ} (he : ε ≠ 0) (x : ℕ → ℝ)
    (hs : ∀ i, normalizedCoinPrefix d (actualCoefficients c d ε) ε x i ≠ 0) :
    HasDerivAt (fun z => coinInterpolantB c d k ε (Function.update x p z))
      (coinGradient c d k ε x p) (x p) := by
  let a := actualCoefficients c d ε
  let X := fun z => Function.update x p z
  have hh := interpolated_phase_derivative c hd hp ε x hs
  have H := smooth_cost_derivative
    (A := fun z j i => quadraticWeight d a ε (X z) i j)
    (β := fun z j i => prefixWeight d a ε (X z) i j)
    (h := fun z => interpolatedPhase c d ε (X z))
    (u := interpolatedPhasePartial c d ε x p)
    (v := fun j i => weightPartial d a ε x p i j)
    (w := fun j i => quadraticWeightPartial d a ε x p i j)
    (z := x p) (d := d)
    (fun j i _ _ _ => quadratic_weight_derivative hd a ε x hp i j (hs j) (hs _))
    (fun j i _ _ _ => prefix_weight_derivative hd a ε x hp i j (hs j))
    (fun j i _ _ _ => hh j i) k (actualTop c) he (by
      intro j hj
      have h := (mem_Icc.mp hj).1
      simpa only [show j-(j-1)=1 by omega] using hh j (j-1))
  simpa only [coinInterpolantB,coinGradient,X,a,Function.update_eq_self] using H

theorem actual_coin_gradient (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d p : ℕ} (hd : 1 ≤ d) (hp : d < p) (k : ℕ) {ε : ℝ} (he : ε ≠ 0) :
    HasDerivAt (fun z => coinInterpolantB c d k ε (Function.update (actualActive c d) p z))
      (coinGradient c d k ε (actualActive c d) p) (actualActive c d p) := by
  apply coin_interpolant_derivative c hd hp k he
  intro i
  rw [actualCoefficients,actual_normalized_prefix c h₀ hc hd]
  exact mul_ne_zero (hc i).ne' (pow_ne_zero _ he)

theorem coin_gradient_estimate {α : Type*} (l : Filter α) (c : α → ℕ → ℕ)
    (ε : α → ℝ) (x μ : α → ℕ → ℝ) {d p k : ℕ} (hd : 1 ≤ d) (hp : d < p) (hk : p ≤ k)
    (he : Tendsto ε l (nhds 0))
    (ha : ∀ j i, i < j → (fun z => actualCoefficients (c z) d (ε z) j i-
      (if i+1=j then 1 else 0)) =O[l] ε)
    (hD : ∀ j r, (fun z => descendingDigits (c z) d j (ε z) r) =O[l] fun _ => (1:ℝ))
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ))
    (fixedRows : ∀ j i, i < j → 0 < i → j ≤ d →
      (fun z => actualPhase (c z) j i) =O[l] fun _ => (1:ℝ))
    (coherent : ∀ r ∈ Ico 1 d,
      (fun z => prescribedDigits (c z) p (r+1)*ε z-μ z r) =O[l] ε) :
    (fun z => coinGradient (c z) d k (ε z) (x z) p-(x z p+commonShift d (μ z))) =O[l] ε := by
  let a z := actualCoefficients (c z) d (ε z)
  let h z := interpolatedPhase (c z) d (ε z) (x z)
  let u z := interpolatedPhasePartial (c z) d (ε z) (x z) p
  let digits (j : ℕ) (z : α) := descendingDigits (c z) d j (ε z)
  have he' : (fun z => ε z^d) =O[l] ε := by
    apply small_power l ε _ hd
    filter_upwards [he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))] with z hz
    simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  have H (j i : ℕ) (hi : i < j) (hij : j-i ≤ d) :
      ((0 < i) → (fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u z j i-(if j=p then 1 else 0)) =O[l] ε) := by
    by_cases hj : d < j
    · have R := active_fraction_estimates l (show d-(j-i) < d by omega) p p j ε a
        (digits j) x he he' ha hx (hD j)
      simp only [u,h,interpolatedPhasePartial,interpolatedPhase,if_pos (And.intro hj (And.intro hi hij))]
      exact ⟨fun _ => R.1,R.2.1⟩
    · simp only [u,h,interpolatedPhasePartial,interpolatedPhase,hj,false_and,if_false,
        if_neg (show j ≠ p by omega),sub_zero]
      exact ⟨fun hi' => fixedRows j i hi hi' (by omega),isBigO_zero ε l⟩
  have Hg : (fun z => coinGradient (c z) d k (ε z) (x z) p-
      (1/2+directGradient d p (h z) p)) =O[l] ε := by
    apply smooth_cost_gradient_error l d p ε
      (fun z j i => quadraticWeight d (a z) (ε z) (x z) i j)
      (fun z j i => prefixWeight d (a z) (ε z) (x z) i j) h u
      (fun z j i => weightPartial d (a z) (ε z) (x z) p i j)
      (fun z j i => quadraticWeightPartial d (a z) (ε z) (x z) p i j)
      he _ k (mem_Icc.mpr ⟨by omega,hk⟩)
    · intro j hj
      have := (mem_Icc.mp hj).1
      exact (H j (j-1) (by omega) (by omega)).2
    · intro j i hi hi' hij
      have A := quadratic_weight_estimates l d p p i j ε a x he he' ha hx
      have B := prefix_weight_estimates l d p p i j ε a x he he' ha hx
      refine ⟨A.1,?_,(H j i hi hij).1 hi',(H j i hi hij).2,B.2.1,A.2.1⟩
      simpa only [sub_add_cancel] using (B.1.trans (he.isBigO_one ℝ)).add
        (isBigO_const_const (1:ℝ) (one_ne_zero : (1:ℝ) ≠ 0) l)
  have eq (z : α) : h z p (p-d)=x z p := by
    simp [h,interpolatedPhase,hp,show p-d < p by omega,show p-(p-d)=d by omega,
      activeFraction,earlierFraction]
  simp_rw [← eq]
  apply gradient_common_shift l ε hd hp h μ _ Hg
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  have hR (i : ℕ) : (fun z => columnRatios d p (a z) (ε z) (x z) i-1) =O[l] ε :=
    (prefix_weight_estimates l d p p (p-d+i+1) (p-d+i+1-1) ε a x he he' ha hx).1
  have h₁ := earlier_fraction_center l ε (fun z => x z p) (digits p)
    (fun z => columnRatios d p (a z) (ε z) (x z)) he (hx p) (hD p) hR (d-r-1)
  have h₂ := coherent r hr
  convert h₁.add h₂ using 1
  funext z
  simp only [h,interpolatedPhase,if_pos (show d < p ∧ p-r < p ∧ r ≤ d by omega),
    activeFraction,show p-(p-r)=r by omega,show d-r-1+1=d-r by omega,
    digits,descendingDigits,show d-(d-r-1)=r+1 by omega,sub_add_sub_cancel,a]

/-- Uniform expansion directly at the interpolated greedy array,
with coordinate derivatives at every active position. -/
theorem greedy_interpolant_expansion (d : ℕ) (hd : 1 ≤ d) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hD : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) :
    ∃ c : ℕ → ℕ, c 0=1 ∧ (∀ i, 0 < (c i:ℝ)) ∧ rowCoins c cs.length=cs ∧ c (cs.length+1)=n ∧
      (∀ p, d < p → p ≤ cs.length+1 →
        HasDerivAt (fun z => coinInterpolantB c d (cs.length+1) T⁻¹
          (Function.update (actualActive c d) p z))
          (coinGradient c d (cs.length+1) T⁻¹ (actualActive c d) p) (actualActive c d p)) ∧
      |sumK d T cs n| ≤ totalKCap d D cs.length ∧
      |T^(d-1)*mean cs n-
        (coinInterpolantB c d (cs.length+1) T⁻¹ (actualActive c d)-phaseHalfSum d cs n/T+
          (sumK d T cs n-phaseHalfSum (d+1) cs n)/T^2)| ≤
        (layersCap d cs.length+expansionCap d D cs.length)/T^3 := by
  obtain ⟨c,h₀,hc,hr,he⟩ := valid_row_coordinates v
  have hp : 0 < T := by linarith
  refine ⟨c,h₀,hc,hr,he,fun p h _ => actual_coin_gradient c h₀ hc hd h _ (inv_ne_zero hp.ne'),
    sum_K_bound d ht hD v b,?_⟩
  rw [coin_interpolant_actual c h₀ hc hd cs.length hp,hr,he]
  exact greedy_two_layer_expansion d hd ht hD v b

end Coins
