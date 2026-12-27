import CoinProof.DepthPropagation

noncomputable section
namespace Coins
open Asymptotics Filter Finset

/-- Entries are indexed by column j and predecessor i, so the lag is j-i.
The predecessor zero is absent from the correction recursion. -/
def retainedEntry (d : ℕ) (f : ℕ → ℕ → ℝ) (j i : ℕ) :=
  if 0 < i ∧ j-i ≤ d then f j i else 0

def retainedMatrix (d : ℕ) (ε : ℝ) (β h : ℕ → ℕ → ℝ) :=
  retainedEntry d fun j i => lowerMultiplier ε (j-i) (β j i) (h j i)

def retainedMatrixPartial (d : ℕ) (ε : ℝ) (β h u v : ℕ → ℕ → ℝ) :=
  retainedEntry d fun j i => lowerPartial ε (j-i) (β j i) (h j i) (u j i) (v j i)

def retainedSource (d : ℕ) (ε : ℝ) (A h : ℕ → ℕ → ℝ) (j : ℕ) :=
  ∑ i : Fin j, retainedEntry d (fun j i =>
    -(ε^(j-i-1))*A j i*P (h j i)/2) j i

def retainedSourcePartial (d : ℕ) (ε : ℝ) (A h u w : ℕ → ℕ → ℝ) (j : ℕ) :=
  ∑ i : Fin j, retainedEntry d (fun j i =>
    quadraticPartial (A j i) (h j i) (u j i) (ε^(j-i)*w j i)) j i

/-- The truncated correction recursion E_j of the manuscript. -/
def smoothCorrection (d : ℕ) (ε : ℝ) (A β h : ℕ → ℕ → ℝ) :=
  triangularSolve (retainedMatrix d ε β h) (retainedSource d ε A h)

def smoothCorrectionPartial (d : ℕ) (ε : ℝ) (A β h u v w : ℕ → ℕ → ℝ) :=
  correctionPartial (retainedMatrix d ε β h) (retainedMatrixPartial d ε β h u v)
    (retainedSource d ε A h) (retainedSourcePartial d ε A h u w)

private theorem source_digit_derivative {lag d : ℕ} (hl : 1 ≤ lag) (hd : lag ≤ d)
    {A h : ℝ → ℝ} {ε u w z : ℝ}
    (ha : HasDerivAt A (ε^d*w) z) (hh : HasDerivAt h (ε^(d-lag)*u) z) :
    HasDerivAt (fun x => -(ε^(lag-1))*A x*P (h x)/2)
      (ε^(d-1)*quadraticPartial (A z) (h z) u (ε^lag*w)) z := by
  have hp := hh.mul ((hasDerivAt_const z (1:ℝ)).sub hh)
  have hc := (((ha.const_mul (-(ε^(lag-1)))).mul hp).div_const 2)
  simp only [Pi.mul_apply,Pi.sub_apply] at hc
  convert hc using 1
  unfold quadraticPartial P
  have e₁ : ε^(lag-1)*ε^(d-lag)=ε^(d-1) := by rw [← pow_add]; congr 1; omega
  have e₂ : ε^(lag-1)*ε^d=ε^(d-1)*ε^lag := by rw [← pow_add,← pow_add]; congr 1; omega
  linear_combination A z*u*(1/2-h z)*e₁ + w*h z*(1-h z)/2*e₂

variable {d : ℕ} {ε z : ℝ} {A β h : ℝ → ℕ → ℕ → ℝ} {u v w : ℕ → ℕ → ℝ}
    (ha : ∀ j i, i < j → 0 < i → j-i ≤ d → HasDerivAt (fun t => A t j i) (ε^d*w j i) z)
    (hb : ∀ j i, i < j → 0 < i → j-i ≤ d → HasDerivAt (fun t => β t j i) (ε^d*v j i) z)
    (hh : ∀ j i, i < j → 0 < i → j-i ≤ d → HasDerivAt (fun t => h t j i) (ε^(d-(j-i))*u j i) z)

include ha hb hh in
theorem smooth_correction_derivative (j : ℕ) :
    HasDerivAt (fun t => smoothCorrection d ε (A t) (β t) (h t) j)
      (ε^(d-1)*smoothCorrectionPartial d ε (A z) (β z) (h z) u v w j) z := by
  apply correction_partial_derivative (M := fun t => retainedMatrix d ε (β t) (h t))
    (b := fun t => retainedSource d ε (A t) (h t))
    (U := retainedMatrixPartial d ε (β z) (h z) u v)
    (g := retainedSourcePartial d ε (A z) (h z) u w)
  · intro k i hi
    by_cases H : 0 < i ∧ k-i ≤ d
    · simpa only [retainedMatrix,retainedMatrixPartial,retainedEntry,if_pos H] using
        lower_multiplier_derivative (by omega : 1 ≤ k-i) H.2
          (hb k i hi H.1 H.2) (hh k i hi H.1 H.2)
    · simpa only [retainedMatrix,retainedMatrixPartial,retainedEntry,if_neg H,mul_zero] using
        hasDerivAt_const z (0:ℝ)
  · intro k
    unfold retainedSource retainedSourcePartial
    rw [mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    by_cases H : 0 < i.val ∧ k-i.val ≤ d
    · simpa only [retainedEntry,if_pos H] using
        source_digit_derivative (show 1 ≤ k-i.val by omega) H.2
          (ha k i i.isLt H.1 H.2) (hh k i i.isLt H.1 H.2)
    · simpa only [retainedEntry,if_neg H,mul_zero] using hasDerivAt_const z (0:ℝ)

/-- B in terms of top digits, earlier fractions and normalized coefficients. -/
def smoothCost (d k : ℕ) (ε : ℝ) (top : ℕ → ℝ) (A β h : ℕ → ℕ → ℝ) :=
  (∑ j ∈ Icc 1 k, ((top j+h j (j-1)-1)/2+smoothCorrection d ε A β h j))/ε^(d-1)

def smoothCostPartial (d k : ℕ) (ε : ℝ) (A β h u v w : ℕ → ℕ → ℝ) :=
  ∑ j ∈ Icc 1 k, (u j (j-1)/2+smoothCorrectionPartial d ε A β h u v w j)

include ha hb hh in
theorem smooth_cost_derivative (k : ℕ) (top : ℕ → ℝ) (he : ε ≠ 0)
    (hr : ∀ j ∈ Icc 1 k, HasDerivAt (fun t => h t j (j-1)) (ε^(d-1)*u j (j-1)) z) :
    HasDerivAt (fun t => smoothCost d k ε top (A t) (β t) (h t))
      (smoothCostPartial d k ε (A z) (β z) (h z) u v w) z := by
  have H (j : ℕ) (hj : j ∈ Icc 1 k) :
      HasDerivAt (fun t => (top j+h t j (j-1)-1)/2+smoothCorrection d ε (A t) (β t) (h t) j)
        (ε^(d-1)*(u j (j-1)/2+smoothCorrectionPartial d ε (A z) (β z) (h z) u v w j)) z := by
    convert ((((hr j hj).const_add (top j)).sub_const 1).div_const 2).add
      (smooth_correction_derivative ha hb hh j) using 1
    ring
  have hc := (HasDerivAt.fun_sum H).div_const (ε^(d-1))
  rw [← mul_sum,mul_div_cancel_left₀ _ (pow_ne_zero _ he)] at hc
  exact hc

section Estimates
open Topology
variable {α : Type*}

private theorem bounded_of_error {l : Filter α} {ε f : α → ℝ} {c : ℝ}
    (he : Tendsto ε l (nhds 0)) (hf : (fun z => f z-c) =O[l] ε) :
    f =O[l] fun _ => (1:ℝ) := by
  simpa only [sub_add_cancel] using (hf.trans (he.isBigO_one ℝ)).add
    (isBigO_const_const c one_ne_zero l)

def directGradient (d p : ℕ) (h : ℕ → ℕ → ℝ) (j : ℕ) :=
  ∑ i : Fin j, retainedEntry d (fun j i => (h j i-1/2)*(if j=p then 1 else 0)) j i

theorem retained_first_order_bounds (l : Filter α) (d p : ℕ)
    (ε : α → ℝ) (A β h u v w : α → ℕ → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0))
    (bounds : ∀ j i : ℕ, i < j → 0 < i → j-i ≤ d →
      ((fun z => A z j i-1) =O[l] ε) ∧
      ((fun z => β z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u z j i-(if j=p then 1 else 0)) =O[l] ε) ∧
      ((fun z => v z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => w z j i) =O[l] fun _ => (1:ℝ))) :
    (∀ j i, i < j →
      ((fun z => retainedMatrix d (ε z) (β z) (h z) j i) =O[l] ε) ∧
      ((fun z => retainedMatrixPartial d (ε z) (β z) (h z) (u z) (v z) j i) =O[l] ε)) ∧
    (∀ j, (fun z => retainedSource d (ε z) (A z) (h z) j) =O[l] fun _ => (1:ℝ)) ∧
    (∀ j, (fun z => retainedSourcePartial d (ε z) (A z) (h z) (u z) (w z) j)
      =O[l] fun _ => (1:ℝ)) ∧
    (∀ j, (fun z => smoothCorrectionPartial d (ε z) (A z) (β z) (h z) (u z) (v z) (w z) j)
      =O[l] fun _ => (1:ℝ)) ∧
    (∀ j, (fun z => smoothCorrectionPartial d (ε z) (A z) (β z) (h z) (u z) (v z) (w z) j-
      directGradient d p (h z) j) =O[l] ε) := by
  have hb : ∀ᶠ z in l, |ε z| ≤ 1 :=
    (he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))).mono fun z hz => by
      simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  have powB (n : ℕ) : (fun z => ε z^n) =O[l] fun _ => (1:ℝ) := (he.pow n).isBigO_one ℝ
  let M z := retainedMatrix d (ε z) (β z) (h z)
  let U z := retainedMatrixPartial d (ε z) (β z) (h z) (u z) (v z)
  let b z := retainedSource d (ε z) (A z) (h z)
  let g z := retainedSourcePartial d (ε z) (A z) (h z) (u z) (w z)
  have mat (k i : ℕ) (hi : i < k) :
      ((fun z => M z k i) =O[l] ε) ∧ ((fun z => U z k i) =O[l] ε) := by
    by_cases H : 0 < i ∧ k-i ≤ d
    · obtain ⟨_,hβ,hh,hu,hv,_⟩ := bounds k i hi H.1 H.2
      have hU := bounded_of_error he hu
      have h₁ := ((small_power l ε hb (show 0 < k-i by omega)).neg_left.mul hβ).mul hh
      have h₂ := ((powB (k-i)).mul hv).mul hh
      have h₃ := hβ.mul hU
      simp only [mul_one] at h₁ h₂ h₃
      simpa only [M,U,retainedMatrix,retainedMatrixPartial,retainedEntry,if_pos H,
        lowerMultiplier,lowerPartial,mul_one] using
        And.intro h₁ ((isBigO_refl ε l).neg_left.mul (h₂.add h₃))
    · simp only [M,U,retainedMatrix,retainedMatrixPartial,retainedEntry,if_neg H]
      exact ⟨isBigO_zero ε l,isBigO_zero ε l⟩
  have src (k : ℕ) : (fun z => b z k) =O[l] fun _ => (1:ℝ) := by
    apply IsBigO.sum
    intro i _
    by_cases H : 0 < i.val ∧ k-i.val ≤ d
    · obtain ⟨ha,_,hh,_⟩ := bounds k i i.isLt H.1 H.2
      have hp := hh.mul ((isBigO_const_const (1:ℝ) one_ne_zero l).sub hh)
      have ht := (((powB (k-i.val-1)).neg_left.mul (bounded_of_error he ha)).mul hp).mul (isBigO_const_const ((2:ℝ)⁻¹) one_ne_zero l)
      simpa only [retainedEntry,if_pos H,P,div_eq_mul_inv,mul_one] using ht
    · simp only [retainedEntry,if_neg H]
      exact isBigO_zero _ _
  have dg (k : ℕ) : (fun z => g z k-directGradient d p (h z) k) =O[l] ε := by
    simp only [g,retainedSourcePartial,directGradient,← sum_sub_distrib]
    apply IsBigO.sum
    intro i _
    by_cases H : 0 < i.val ∧ k-i.val ≤ d
    · obtain ⟨ha,_,hh,hu,_,hw⟩ := bounds k i i.isLt H.1 H.2
      simp only [retainedEntry,if_pos H]
      exact retained_quadratic_gradient_error l ε _ _ _ _ _ he ha hh hu
        (by simpa only [mul_one] using (small_power l ε hb (show 0 < k-i.val by omega)).mul hw)
    · simp only [retainedEntry,if_neg H,sub_self]
      exact isBigO_zero ε l
  have bg (k : ℕ) : (fun z => g z k) =O[l] fun _ => (1:ℝ) := by
    have hh : (fun z => directGradient d p (h z) k) =O[l] fun _ => (1:ℝ) := by
      apply IsBigO.sum
      intro i _
      by_cases H : 0 < i.val ∧ k-i.val ≤ d
      · have hb' := (bounds k i i.isLt H.1 H.2).2.2.1
        simpa only [retainedEntry,if_pos H,mul_one] using
          (hb'.sub (isBigO_const_const (1/2:ℝ) one_ne_zero l)).mul
            (isBigO_const_const (if k=p then (1:ℝ) else 0) one_ne_zero l)
      · simp only [retainedEntry,if_neg H]
        exact isBigO_zero _ _
    simpa only [sub_add_cancel] using ((dg k).trans (he.isBigO_one ℝ)).add hh
  have hc (j : ℕ) := correction_partial_error l ε M b (he.isBigO_one ℝ)
    (fun k i hi => (mat k i hi).1) src U g (fun k i hi => (mat k i hi).2) bg j
  refine ⟨mat,src,bg,fun j => ?_,fun j => ?_⟩
  · simpa only [sub_add_cancel,M,b,U,g,smoothCorrectionPartial] using
      ((hc j).trans (he.isBigO_one ℝ)).add (bg j)
  · simpa only [sub_add_sub_cancel,M,b,U,g,smoothCorrectionPartial] using (hc j).add (dg j)

theorem smooth_correction_gradient_error (l : Filter α) (d p : ℕ)
    (ε : α → ℝ) (A β h u v w : α → ℕ → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0))
    (bounds : ∀ j i : ℕ, i < j → 0 < i → j-i ≤ d →
      ((fun z => A z j i-1) =O[l] ε) ∧
      ((fun z => β z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u z j i-(if j=p then 1 else 0)) =O[l] ε) ∧
      ((fun z => v z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => w z j i) =O[l] fun _ => (1:ℝ))) (j : ℕ) :
    (fun z => smoothCorrectionPartial d (ε z) (A z) (β z) (h z) (u z) (v z) (w z) j-
      directGradient d p (h z) j) =O[l] ε := by
  exact (retained_first_order_bounds l d p ε A β h u v w he bounds).2.2.2.2 j

theorem smooth_cost_gradient_error (l : Filter α) (d p : ℕ)
    (ε : α → ℝ) (A β h u v w : α → ℕ → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0))
    (bounds : ∀ j i : ℕ, i < j → 0 < i → j-i ≤ d →
      ((fun z => A z j i-1) =O[l] ε) ∧
      ((fun z => β z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u z j i-(if j=p then 1 else 0)) =O[l] ε) ∧
      ((fun z => v z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => w z j i) =O[l] fun _ => (1:ℝ)))
    (k : ℕ) (hp : p ∈ Icc 1 k)
    (top : ∀ j ∈ Icc 1 k, (fun z => u z j (j-1)-(if j=p then 1 else 0)) =O[l] ε) :
    (fun z => smoothCostPartial d k (ε z) (A z) (β z) (h z) (u z) (v z) (w z)-
      (1/2+directGradient d p (h z) p)) =O[l] ε := by
  have H (j : ℕ) (hj : j ∈ Icc 1 k) :
      (fun z => (u z j (j-1)/2+smoothCorrectionPartial d (ε z) (A z) (β z)
          (h z) (u z) (v z) (w z) j)-
        (if j=p then 1/2+directGradient d p (h z) p else 0)) =O[l] ε := by
    have H₁ := (top j hj).const_mul_left (1/2:ℝ)
    have H₂ := smooth_correction_gradient_error l d p ε A β h u v w he bounds j
    convert H₁.add H₂ using 1
    funext z
    by_cases h₀ : j=p
    · subst j; simp only [if_true]; ring
    · simp [directGradient,retainedEntry,h₀]
      ring
  have S := IsBigO.sum (s := Icc 1 k) H
  simpa only [sum_sub_distrib,sum_ite_eq',hp,if_true,smoothCostPartial] using S

end Estimates
end Coins
