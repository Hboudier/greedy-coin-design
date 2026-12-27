import CoinProof.DepthHessian
import CoinProof.DepthGradient

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- Derivative in direction q of the scaled fraction sensitivity in direction p. -/
def interpolatedPhaseMixed (c : ℕ → ℕ) (d : ℕ) (ε : ℝ) (x : ℕ → ℝ) (p q j i : ℕ) :=
  let a := actualCoefficients c d ε
  if d < j ∧ i < j ∧ j-i ≤ d then
    earlierMixed d ε (x j) (if j=p then 1 else 0) (if j=q then 1 else 0)
      (descendingDigits c d j ε) (columnRatios d j a ε x)
      (columnRatioPartials d j a ε x p) (columnRatioPartials d j a ε x q)
      (fun r => ratioSensitivityPartial d a ε x p q (j-d+r+1)) (d-(j-i))
  else 0

theorem interpolated_phase_mixed (c : ℕ → ℕ) {d q : ℕ} (hd : 1 ≤ d) (hq : d < q)
    (ε : ℝ) (x : ℕ → ℝ)
    (hs : ∀ i, normalizedCoinPrefix d (actualCoefficients c d ε) ε x i ≠ 0) (p j i : ℕ) :
    HasDerivAt (fun z => interpolatedPhasePartial c d ε (Function.update x q z) p j i)
      (interpolatedPhaseMixed c d ε x p q j i) (x q) := by
  by_cases H : d < j ∧ i < j ∧ j-i ≤ d
  · simp only [interpolatedPhasePartial,interpolatedPhaseMixed,if_pos H]
    apply active_fraction_mixed hd hq (Nat.sub_le _ _) _ _ _ _ _ (fun t _ => hs _)
    intro t _
    exact div_ne_zero (hs _) (hs _)
  · simpa only [interpolatedPhasePartial,interpolatedPhaseMixed,if_neg H] using
      hasDerivAt_const (x q) (0:ℝ)

/-- The normalized Hessian uses exactly the same fixed greedy digits as B. -/
def coinHessian (c : ℕ → ℕ) (d k : ℕ) (ε : ℝ) (x : ℕ → ℝ) (p q : ℕ) :=
  let a := actualCoefficients c d ε
  let A j i := quadraticWeight d a ε x i j
  let β j i := prefixWeight d a ε x i j
  let h := interpolatedPhase c d ε x
  let u := interpolatedPhasePartial c d ε x
  let v t j i := weightPartial d a ε x t i j
  let w t j i := quadraticWeightPartial d a ε x t i j
  let dh j i := ε^(d-(j-i))*u q j i
  let du := interpolatedPhaseMixed c d ε x p q
  smoothCostMixed k (retainedMatrix d ε β h)
    (retainedMatrixPartial d ε β h (u p) (v p))
    (fun j i => ε^(d-1)*retainedMatrixPartial d ε β h (u q) (v q) j i)
    (retainedMatrixMixed d ε β h (u p) (v p) (fun j i => ε^d*v q j i) dh du
      (fun j i => weightMixed d a ε x p q i j))
    (retainedSource d ε A h) (retainedSourcePartial d ε A h (u p) (w p))
    (retainedSourceMixed d ε A h (u p) (w p) (fun j i => ε^d*w q j i) dh du
      (fun j i => quadraticWeightMixed d a ε x p q i j))
    (fun j => ε^(d-1)*smoothCorrectionPartial d ε A β h (u q) (v q) (w q) j)
    (fun j => du j (j-1))

theorem coin_gradient_derivative (c : ℕ → ℕ) {d q : ℕ} (hd : 1 ≤ d) (hq : d < q)
    (k : ℕ) (ε : ℝ) (x : ℕ → ℝ)
    (hs : ∀ i, normalizedCoinPrefix d (actualCoefficients c d ε) ε x i ≠ 0) (p : ℕ) :
    HasDerivAt (fun z => coinGradient c d k ε (Function.update x q z) p)
      (coinHessian c d k ε x p q) (x q) := by
  let a := actualCoefficients c d ε
  let X := fun z => Function.update x q z
  have H := smooth_cost_mixed_derivative (d := d) k ε
    (fun z j i => quadraticWeight d a ε (X z) i j)
    (fun z j i => prefixWeight d a ε (X z) i j)
    (fun z => interpolatedPhase c d ε (X z))
    (fun z => interpolatedPhasePartial c d ε (X z) p)
    (fun z j i => weightPartial d a ε (X z) p i j)
    (fun z j i => quadraticWeightPartial d a ε (X z) p i j)
    (interpolatedPhasePartial c d ε x q)
    (fun j i => weightPartial d a ε x q i j)
    (fun j i => quadraticWeightPartial d a ε x q i j)
    (interpolatedPhaseMixed c d ε x p q)
    (fun j i => weightMixed d a ε x p q i j)
    (fun j i => quadraticWeightMixed d a ε x p q i j) (x q)
    (fun j i _ _ _ => quadratic_weight_derivative hd a ε x hq i j (hs j) (hs _))
    (fun j i _ _ _ => prefix_weight_derivative hd a ε x hq i j (hs j))
    (fun j i _ _ _ => interpolated_phase_derivative c hd hq ε x hs j i)
    (fun j i _ _ _ => interpolated_phase_mixed c hd hq ε x hs p j i)
    (fun j i _ _ _ => weight_partial_derivative hd a ε x p hq i j (hs j))
    (fun j i _ _ _ => quadratic_weight_mixed_derivative hd a ε x p hq i j (hs j) (hs _))
    (fun j _ => interpolated_phase_mixed c hd hq ε x hs p j (j-1))
  simpa only [coinGradient,coinHessian,X,a,Function.update_eq_self] using H

/-- Every mixed partial of the actual interpolant differs from the identity
entry by O(ε). The filter may range over digit arrays and evaluation points
simultaneously. Coherence of the earlier rows is unnecessary for this bound. -/
theorem coin_hessian_estimate {α : Type*} (l : Filter α) (c : α → ℕ → ℕ)
    (ε : α → ℝ) (x : α → ℕ → ℝ) {d p q k : ℕ} (hd : 1 ≤ d) (hp : d < p)
    (hq : d < q) (hk : p ≤ k)
    (he : Tendsto ε l (nhds 0))
    (ha : ∀ j i, i < j → (fun z => actualCoefficients (c z) d (ε z) j i-
      (if i+1=j then 1 else 0)) =O[l] ε)
    (hD : ∀ j r, (fun z => descendingDigits (c z) d j (ε z) r) =O[l] fun _ => (1:ℝ))
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ))
    (fixedRows : ∀ j i, i < j → 0 < i → j ≤ d →
      (fun z => actualPhase (c z) j i) =O[l] fun _ => (1:ℝ)) :
    (fun z => coinHessian (c z) d k (ε z) (x z) p q-(if p=q then 1 else 0)) =O[l] ε := by
  let a z := actualCoefficients (c z) d (ε z)
  let A z j i := quadraticWeight d (a z) (ε z) (x z) i j
  let β z j i := prefixWeight d (a z) (ε z) (x z) i j
  let h z := interpolatedPhase (c z) d (ε z) (x z)
  let u t z := interpolatedPhasePartial (c z) d (ε z) (x z) t
  let v t z j i := weightPartial d (a z) (ε z) (x z) t i j
  let w t z j i := quadraticWeightPartial d (a z) (ε z) (x z) t i j
  let du z := interpolatedPhaseMixed (c z) d (ε z) (x z) p q
  let dh z j i := ε z^(d-(j-i))*u q z j i
  let dv z j i := weightMixed d (a z) (ε z) (x z) p q i j
  let dw z j i := quadraticWeightMixed d (a z) (ε z) (x z) p q i j
  have eb := he.isBigO_one ℝ
  have es : ∀ᶠ z in l, |ε z| ≤ 1 :=
    (he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))).mono fun z hz => by
      simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  have ed := small_power l ε es hd
  have bounded {f : α → ℝ} {b : ℝ} (hf : (fun z => f z-b) =O[l] ε) :
      f =O[l] fun _ => (1:ℝ) := by
    simpa only [sub_add_cancel] using (hf.trans eb).add (isBigO_const_const b one_ne_zero l)
  have phase (t : ℕ) (ht : d < t) (j i : ℕ) (hi : i < j) (hl : j-i ≤ d) :
      (0 < i → (fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u t z j i-(if j=t then 1 else 0)) =O[l] ε) ∧
      ((fun z => interpolatedPhaseMixed (c z) d (ε z) (x z) t q j i) =O[l] ε) := by
    by_cases hj : d < j
    · have R := active_fraction_estimates l (show d-(j-i) < d by omega) t q j ε a
        (fun z => descendingDigits (c z) d j (ε z)) x he ed ha hx (hD j)
      simp only [u,h,interpolatedPhasePartial,interpolatedPhase,interpolatedPhaseMixed,
        if_pos (And.intro hj (And.intro hi hl))]
      exact ⟨fun _ => R.1,R.2⟩
    · simp only [u,h,interpolatedPhasePartial,interpolatedPhase,interpolatedPhaseMixed,
        hj,false_and,if_false,if_neg (show j ≠ t by omega),sub_zero]
      exact ⟨fun hi' => fixedRows j i hi hi' (by omega),isBigO_zero ε l,isBigO_zero ε l⟩
  have hA (t j i : ℕ) := quadratic_weight_estimates l d t q i j ε a x he ed ha hx
  have hB (t j i : ℕ) := prefix_weight_estimates l d t q i j ε a x he ed ha hx
  have R := fun t (ht : d < t) => retained_first_order_bounds l d t ε A β h (u t) (v t) (w t)
    he (fun j i hi hi' hl =>
      ⟨(hA t j i).1,bounded (hB t j i).1,(phase t ht j i hi hl).1 hi',
        (phase t ht j i hi hl).2.1,(hB t j i).2.1,(hA t j i).2.1⟩)
  have hdH (j i : ℕ) (hi : i < j) (hl : j-i ≤ d) :
      (fun z => dh z j i-(if j=q ∧ j-i=d then 1 else 0)) =O[l] ε := by
    have hu := (phase q hq j i hi hl).2.1
    by_cases heq : j-i=d
    · simpa only [dh,heq,Nat.sub_self,pow_zero,one_mul,and_true] using hu
    · simpa only [dh,heq,and_false,if_false,sub_zero,mul_one] using
        (small_power l ε es (show 0 < d-(j-i) by omega)).mul (bounded hu)
  have eqb (j i : ℕ) := (R p hp).1 j i
  refine smooth_cost_mixed_error l d k p q ε
    (fun z => retainedMatrix d (ε z) (β z) (h z))
    (fun z => retainedMatrixPartial d (ε z) (β z) (h z) (u p z) (v p z))
    (fun z j i => ε z^(d-1)*retainedMatrixPartial d (ε z) (β z) (h z) (u q z) (v q z) j i)
    (fun z => retainedMatrixMixed d (ε z) (β z) (h z) (u p z) (v p z)
      (fun j i => ε z^d*v q z j i) (dh z) (du z) (dv z))
    (fun z => retainedSource d (ε z) (A z) (h z))
    (fun z => retainedSourcePartial d (ε z) (A z) (h z) (u p z) (w p z))
    (fun z => retainedSourceMixed d (ε z) (A z) (h z) (u p z) (w p z)
      (fun j i => ε z^d*w q z j i) (dh z) (du z) (dw z))
    (fun z j => ε z^(d-1)*smoothCorrectionPartial d (ε z) (A z) (β z) (h z)
      (u q z) (v q z) (w q z) j)
    (fun z j => du z j (j-1)) he hd hp hk
    (fun j i hi => (eqb j i hi).1) (fun j i hi => (eqb j i hi).2) ?_ ?_
    (R p hp).2.1 (R p hp).2.2.1 ?_ ?_ ?_
  · intro j i hi
    simpa only [one_mul] using ((he.pow (d-1)).isBigO_one ℝ).mul ((R q hq).1 j i hi).2
  · intro j i hi
    by_cases H : 0 < i ∧ j-i ≤ d
    · obtain ⟨hh,hu,hdu⟩ := phase p hp j i hi H.2
      have db : (fun z => ε z^d*v q z j i) =O[l] fun _ => (1:ℝ) := by
        simpa only [mul_one] using (ed.trans eb).mul (hB q j i).2.1
      simp only [retainedMatrixMixed,retainedEntry,if_pos H]
      exact (lower_multiplier_errors l ε eb (j-i) (small_power l ε es (by omega))
        _ _ _ _ _ _ _ _ (bounded (hB p j i).1) (hh H.1) (bounded hu) (hB p j i).2.1
        db (bounded (hdH j i hi H.2)) (hdu.trans eb) (hB p j i).2.2).2.2
    · simp only [retainedMatrixMixed,retainedEntry,if_neg H]
      exact isBigO_zero _ _
  · intro j
    simpa only [mul_one] using ((he.pow (d-1)).isBigO_one ℝ).mul ((R q hq).2.2.2.1 j)
  · apply retained_source_hessian_error l d p q ε A h (u p) (w p)
      (fun z j i => ε z^d*w q z j i) dh du dw hd hp he
    intro j i hi hi' hl
    obtain ⟨hh,hu,hdu⟩ := phase p hp j i hi hl
    exact ⟨(hA p j i).1,hh hi',hu,(hA p j i).2.1,
      by simpa only [mul_one] using ed.mul (hA q j i).2.1,
      hdH j i hi hl,hdu,(hA p j i).2.2⟩
  · intro j hj
    have := (mem_Icc.mp hj).1
    exact (phase p hp j (j-1) (by omega) (by omega)).2.2

end Coins
