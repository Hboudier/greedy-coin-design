import CoinProof.DepthSource

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

def commonShift (d : ℕ) (μ : ℕ → ℝ) := ∑ r ∈ Ico 1 d, (μ r-1/2)

theorem direct_gradient_lags {p d : ℕ} (hd : 1 ≤ d) (hp : d < p) (h : ℕ → ℕ → ℝ) :
    1/2+directGradient d p h p = h p (p-d)+commonShift d (fun r => h p (p-r)) := by
  have H : directGradient d p h p = ∑ r ∈ Ico 1 (d+1), (h p (p-r)-1/2) := by
    simp only [directGradient,retainedEntry,if_true,mul_one,← sum_filter]
    refine sum_bij (fun i _ => p-i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi
      rw [mem_Ico]
      have := i.isLt
      dsimp only
      omega
    · intro i hi j hj eq
      apply Fin.ext
      dsimp only at eq
      have h₁ := i.isLt
      have h₂ := j.isLt
      omega
    · intro r hr
      rw [mem_Ico] at hr
      refine ⟨⟨p-r,by omega⟩,?_,?_⟩
      · simp only [mem_filter,mem_univ,true_and]; omega
      · dsimp; omega
    · intro i _
      rw [Nat.sub_sub_self i.isLt.le]
  rw [H,sum_Ico_succ_top hd]
  unfold commonShift
  ring

theorem common_shift_bound {α : Type*} (l : Filter α) (d : ℕ) (μ : α → ℕ → ℝ)
    (hμ : ∀ r ∈ Ico 1 d, (fun z => μ z r) =O[l] fun _ => (1:ℝ)) :
    (fun z => commonShift d (μ z)) =O[l] fun _ => (1:ℝ) :=
  IsBigO.sum fun r hr => (hμ r hr).sub (isBigO_const_const (1/2:ℝ) one_ne_zero l)

theorem gradient_common_shift {α : Type*} (l : Filter α) (ε : α → ℝ)
    {p d : ℕ} (hd : 1 ≤ d) (hp : d < p) (h : α → ℕ → ℕ → ℝ)
    (μ : α → ℕ → ℝ) (g : α → ℝ)
    (hg : (fun z => g z-(1/2+directGradient d p (h z) p)) =O[l] ε)
    (coherent : ∀ r ∈ Ico 1 d, (fun z => h z p (p-r)-μ z r) =O[l] ε) :
    (fun z => g z-(h z p (p-d)+commonShift d (μ z))) =O[l] ε := by
  have hs : (fun z => ∑ r ∈ Ico 1 d, (h z p (p-r)-μ z r)) =O[l] ε :=
    IsBigO.sum coherent
  convert hg.add hs using 1
  funext z
  rw [direct_gradient_lags hd hp]
  unfold commonShift
  simp only [sum_sub_distrib]
  ring


/-- The leading shift can be taken from the fixed digit row. Changes in
the active coordinate therefore do not change this choice of shift. -/
theorem earlier_fraction_center {α : Type*} (l : Filter α) (ε x : α → ℝ)
    (a R : α → ℕ → ℝ) (he : Tendsto ε l (nhds 0))
    (hx : x =O[l] fun _ => (1:ℝ))
    (ha : ∀ i, (fun z => a z i) =O[l] fun _ => (1:ℝ))
    (hR : ∀ i, (fun z => R z i-1) =O[l] ε) (r : ℕ) :
    (fun z => earlierFraction (ε z) (x z) (a z) (R z) (r+1)-a z r) =O[l] ε := by
  have ht : Tendsto (fun z => R z r) l (nhds 1) := by
    simpa only [zero_add,sub_add_cancel] using
      ((hR r).trans_tendsto he).add (tendsto_const_nhds (x := (1:ℝ)))
  have hb := earlier_fraction_bound l ε x a R he hx ha hR r
  have h₁ := (isBigO_refl ε l).mul hb
  have h₂ := (hR r).mul (ha r)
  have H := (h₁.sub h₂).mul ((ht.inv₀ one_ne_zero).isBigO_one ℝ)
  simp only [mul_one] at H
  apply H.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [ht.eventually_ne one_ne_zero] with z hz
  rw [earlierFraction]
  field_simp
  ring

/-- For column j>d, descending step i uses the normalized ratio at j-d+i+1. -/
def columnRatios (d j : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  normalizedCoinRatio d a ε x (j-d+i+1)

def columnRatioPartials (d j : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p i : ℕ) :=
  normalizedRatioSensitivity d a ε x p (j-d+i+1)

def activeFraction (d j : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (digits x : ℕ → ℝ) :=
  earlierFraction ε (x j) digits (columnRatios d j a ε x)

def activeFractionPartial (d j : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (digits x : ℕ → ℝ) (p : ℕ) :=
  earlierSensitivity d ε (x j) (if j=p then 1 else 0) digits
    (columnRatios d j a ε x) (columnRatioPartials d j a ε x p)

private theorem update_partial (x : ℕ → ℝ) (p j : ℕ) :
    HasDerivAt (fun z => Function.update x p z j) (if j=p then 1 else 0) (x p) := by
  by_cases h : j=p
  · subst j; simpa [id] using hasDerivAt_id (x p)
  · simpa only [Function.update_of_ne h,if_neg h] using hasDerivAt_const (x p) (x j)

theorem active_fraction_derivative {d j p r : ℕ} (hd : 0 < d) (hp : d < p) (hr : r ≤ d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (digits x : ℕ → ℝ)
    (hs : ∀ i < r, normalizedCoinPrefix d a ε x (j-d+i) ≠ 0)
    (hn : ∀ i < r, columnRatios d j a ε x i ≠ 0) :
    HasDerivAt (fun z => activeFraction d j a ε digits (Function.update x p z) r)
      (ε^r*activeFractionPartial d j a ε digits x p r) (x p) := by
  have H := earlier_fraction_derivative d ε _ digits _
    (fun z => columnRatios d j a ε (Function.update x p z))
    (columnRatioPartials d j a ε x p) _ (update_partial x p j) hr
    (fun i hi => normalized_ratio_derivative hd a ε x hp (j-d+i+1) (hs i hi))
    (by simpa only [Function.update_eq_self] using hn)
  simpa only [Function.update_eq_self,activeFraction,activeFractionPartial] using H

theorem active_fraction_mixed {d j q r : ℕ} (hd : 0 < d) (hq : d < q) (hr : r ≤ d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (digits x : ℕ → ℝ) (p : ℕ)
    (hs : ∀ i < r, normalizedCoinPrefix d a ε x (j-d+i) ≠ 0)
    (hn : ∀ i < r, columnRatios d j a ε x i ≠ 0) :
    HasDerivAt (fun z => activeFractionPartial d j a ε digits (Function.update x q z) p r)
      (earlierMixed d ε (x j) (if j=p then 1 else 0) (if j=q then 1 else 0) digits
        (columnRatios d j a ε x) (columnRatioPartials d j a ε x p)
        (columnRatioPartials d j a ε x q)
        (fun i => ratioSensitivityPartial d a ε x p q (j-d+i+1)) r) (x q) := by
  have H := earlier_sensitivity_derivative d ε (if j=p then 1 else 0) _ digits _
    (fun z => columnRatios d j a ε (Function.update x q z))
    (fun z => columnRatioPartials d j a ε (Function.update x q z) p)
    (columnRatioPartials d j a ε x q)
    (fun i => ratioSensitivityPartial d a ε x p q (j-d+i+1)) _ (update_partial x q j) hr
    (fun i hi => normalized_ratio_derivative hd a ε x hq (j-d+i+1) (hs i hi))
    (fun i hi => ratio_sensitivity_derivative hd a ε x p hq (j-d+i+1) (hs i hi))
    (by simpa only [Function.update_eq_self] using hn)
  simpa only [Function.update_eq_self,activeFractionPartial] using H

theorem active_fraction_estimates {α : Type*} (l : Filter α)
    {d r : ℕ} (hr : r < d) (p q j : ℕ) (ε : α → ℝ)
    (a : α → ℕ → ℕ → ℝ) (digits x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i < j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ))
    (hd : ∀ i, (fun z => digits z i) =O[l] fun _ => (1:ℝ)) :
    ((fun z => activeFraction d j (a z) (ε z) (digits z) (x z) r) =O[l] fun _ => (1:ℝ)) ∧
    ((fun z => activeFractionPartial d j (a z) (ε z) (digits z) (x z) p r-
      (if j=p then 1 else 0)) =O[l] ε) ∧
    ((fun z => earlierMixed d (ε z) (x z j) (if j=p then 1 else 0) (if j=q then 1 else 0)
      (digits z) (columnRatios d j (a z) (ε z) (x z))
      (columnRatioPartials d j (a z) (ε z) (x z) p)
      (columnRatioPartials d j (a z) (ε z) (x z) q)
      (fun i => ratioSensitivityPartial d (a z) (ε z) (x z) p q (j-d+i+1)) r) =O[l] ε) := by
  let R z := columnRatios d j (a z) (ε z) (x z)
  let U k z := columnRatioPartials d j (a z) (ε z) (x z) k
  let W z i := ratioSensitivityPartial d (a z) (ε z) (x z) p q (j-d+i+1)
  have H (k i : ℕ) := prefix_weight_estimates l d k q (j-d+i+1) (j-d+i+1-1) ε a x he hε ha hx
  have hR (i : ℕ) : (fun z => R z i-1) =O[l] ε := (H p i).1
  have hU (k i : ℕ) : (fun z => U k z i) =O[l] fun _ => (1:ℝ) := (H k i).2.1
  have hW (i : ℕ) : (fun z => W z i) =O[l] fun _ => (1:ℝ) := (H p i).2.2
  exact ⟨earlier_fraction_bound l ε _ digits R he (hx j) hd hR r,
    earlier_sensitivity_error l ε _ digits R he (hx j) hd hR d _ (U p) (hU p) hr,
    earlier_mixed_error l ε _ digits R he (hx j) hd hR d _ _ (U p) (U q) W
      (hU p) (hU q) hW hr⟩

end Coins
