import CoinProof.DepthCenter

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- Mixed derivative of the direct retained source in two active directions.
The derivative arrays are unscaled here. -/
def retainedSourceMixed (d : ℕ) (ε : ℝ) (A h u w da dh du dw : ℕ → ℕ → ℝ)
    (j : ℕ) :=
  ∑ i : Fin j, retainedEntry d (fun j i =>
    quadraticMixed (A j i) (h j i) (u j i) (ε^(j-i)*w j i)
      (da j i) (dh j i) (du j i) (ε^(j-i)*dw j i)) j i

/-- The active quadratic contributes to the Hessian only at the last
retained lag. Earlier lags have a vanishing unscaled fraction derivative. -/
theorem retained_source_mixed_error {α : Type*} (l : Filter α) (d p q : ℕ)
    (ε : α → ℝ) (A h u w da dh du dw : α → ℕ → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0))
    (bounds : ∀ j i, i < j → 0 < i → j-i ≤ d →
      ((fun z => A z j i-1) =O[l] ε) ∧
      ((fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u z j i-(if j=p then 1 else 0)) =O[l] ε) ∧
      ((fun z => w z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => da z j i) =O[l] ε) ∧
      ((fun z => dh z j i-(if j=q ∧ j-i=d then 1 else 0)) =O[l] ε) ∧
      ((fun z => du z j i) =O[l] ε) ∧
      ((fun z => dw z j i) =O[l] fun _ => (1:ℝ)))
    (j : ℕ) :
    (fun z => retainedSourceMixed d (ε z) (A z) (h z) (u z) (w z)
        (da z) (dh z) (du z) (dw z) j -
      ∑ i : Fin j, retainedEntry d (fun j i =>
        (if j=q ∧ j-i=d then (1:ℝ) else 0)*(if j=p then 1 else 0)) j i) =O[l] ε := by
  simp only [retainedSourceMixed,← sum_sub_distrib]
  apply IsBigO.sum
  intro i _
  by_cases H : 0 < i.val ∧ j-i.val ≤ d
  · obtain ⟨ha,hh,hu,hw,hda,hdh,hdu,hdw⟩ := bounds j i i.isLt H.1 H.2
    have hp : ∀ᶠ z in l, |ε z| ≤ 1 :=
      (he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))).mono fun z hz => by
        simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
    have hv : (fun z => ε z^(j-i.val)*w z j i) =O[l] ε := by
      simpa only [mul_one] using (small_power l ε hp (show 0 < j-i.val by have := i.isLt; omega)).mul hw
    have hdv : (fun z => ε z^(j-i.val)*dw z j i) =O[l] ε := by
      simpa only [mul_one] using (small_power l ε hp (show 0 < j-i.val by have := i.isLt; omega)).mul hdw
    simpa only [retainedEntry,if_pos H] using
      retained_quadratic_hessian_error l ε _ _ _ _ _ _ _ _ _ _ he ha hh hu hv hda hdh hdu hdv
  · simp only [retainedEntry,if_neg H,sub_self]
    exact isBigO_zero ε l

/-- The recursive corrections preserve the leading mixed source when the
coefficient matrix and its differentiated entries are small. -/
theorem retained_correction_mixed_error {α : Type*} (l : Filter α)
    (ε : α → ℝ) (M U V W : α → ℕ → ℕ → ℝ) (b g h y : α → ℕ → ℝ)
    (target : ℕ → ℝ) (he : Tendsto ε l (nhds 0))
    (hm : ∀ j i, i<j → (fun z => M z j i) =O[l] ε)
    (hu : ∀ j i, i<j → (fun z => U z j i) =O[l] ε)
    (hv : ∀ j i, i<j → (fun z => V z j i) =O[l] ε)
    (hw : ∀ j i, i<j → (fun z => W z j i) =O[l] ε)
    (hb : ∀ j, (fun z => b z j) =O[l] fun _ => (1:ℝ))
    (hg : ∀ j, (fun z => g z j) =O[l] fun _ => (1:ℝ))
    (hy : ∀ j, (fun z => y z j) =O[l] fun _ => (1:ℝ))
    (hh : ∀ j, (fun z => h z j-target j) =O[l] ε) (j : ℕ) :
    (fun z => correctionMixed (M z) (U z) (V z) (W z) (b z) (g z) (h z) (y z) j -
      target j) =O[l] ε := by
  have hh' (k : ℕ) : (fun z => h z k) =O[l] fun _ => (1:ℝ) := by
    simpa only [sub_add_cancel] using (((hh k).trans (he.isBigO_one ℝ)).add
      (isBigO_const_const (target k) one_ne_zero l))
  simpa only [sub_add_sub_cancel] using
    (correction_mixed_error l ε M b (he.isBigO_one ℝ) hm hb U V W g h y hu hv hw hg hh' hy j).add (hh j)

/-- Sum of the normalized correction Hessian and the top-fraction Hessian.
The source estimate is separate from the triangular propagation estimate. -/
def smoothCostMixed (k : ℕ)
    (M U V W : ℕ → ℕ → ℝ) (b g h y : ℕ → ℝ) (topMixed : ℕ → ℝ) :=
  ∑ j ∈ Icc 1 k, (topMixed j / 2 + correctionMixed M U V W b g h y j)

theorem smooth_cost_mixed_error {α : Type*} (l : Filter α) (d k p q : ℕ)
    (ε : α → ℝ) (M U V W : α → ℕ → ℕ → ℝ) (b g h y top : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hd : 1 ≤ d) (hp : d < p) (hpk : p ≤ k)
    (hm : ∀ j i, i<j → (fun z => M z j i) =O[l] ε)
    (hu : ∀ j i, i<j → (fun z => U z j i) =O[l] ε)
    (hv : ∀ j i, i<j → (fun z => V z j i) =O[l] ε)
    (hw : ∀ j i, i<j → (fun z => W z j i) =O[l] ε)
    (hb : ∀ j, (fun z => b z j) =O[l] fun _ => (1:ℝ))
    (hg : ∀ j, (fun z => g z j) =O[l] fun _ => (1:ℝ))
    (hy : ∀ j, (fun z => y z j) =O[l] fun _ => (1:ℝ))
    (hh : ∀ j, (fun z => h z j-(if j=p ∧ p=q then 1 else 0)) =O[l] ε)
    (ht : ∀ j ∈ Icc 1 k, (fun z => top z j) =O[l] ε) :
    (fun z => smoothCostMixed k (M z) (U z) (V z) (W z)
        (b z) (g z) (h z) (y z) (top z) - (if p=q then 1 else 0)) =O[l] ε := by
  have H (j : ℕ) (hj : j ∈ Icc 1 k) :
      (fun z => top z j/2+correctionMixed (M z) (U z) (V z) (W z)
        (b z) (g z) (h z) (y z) j-(if j=p ∧ p=q then 1 else 0)) =O[l] ε := by
    have hc := retained_correction_mixed_error l ε M U V W b g h y
      (fun j => if j=p ∧ p=q then 1 else 0) he hm hu hv hw hb hg hy hh j
    convert ((ht j hj).const_mul_left (1/2:ℝ)).add hc using 1
    funext z
    ring
  have hs := IsBigO.sum (s := Icc 1 k) H
  have heq : (∑ j ∈ Icc 1 k, (if j=p ∧ p=q then (1:ℝ) else 0)) =
      (if p=q then 1 else 0) := by
    by_cases h : p=q
    · simp [h,show q ∈ Icc 1 k by apply mem_Icc.mpr; omega]
    · simp [h]
  simpa only [smoothCostMixed,sum_sub_distrib,heq] using hs

/-- The derivative of the first-direction retained matrix in the
second direction. -/
def retainedMatrixMixed (d : ℕ) (ε : ℝ) (β h u v db dh du dv : ℕ → ℕ → ℝ) :=
  retainedEntry d (fun j i => lowerMixed ε (j-i) (β j i) (h j i)
    (u j i) (v j i) (db j i) (dh j i) (du j i) (dv j i))

/-- Differentiate the normalized gradient of the full retained cost.
The directions of the fractions carry their lag-dependent powers of ε.
All derivatives of the coefficient arrays are explicit. -/
theorem smooth_cost_mixed_derivative {d : ℕ} (k : ℕ) (ε : ℝ)
    (A β h u v w : ℝ → ℕ → ℕ → ℝ)
    (uq vq wq du dv dw : ℕ → ℕ → ℝ) (z : ℝ)
    (ha : ∀ j i, i < j → 0 < i → j-i ≤ d →
      HasDerivAt (fun t => A t j i) (ε^d*wq j i) z)
    (hb : ∀ j i, i < j → 0 < i → j-i ≤ d →
      HasDerivAt (fun t => β t j i) (ε^d*vq j i) z)
    (hh : ∀ j i, i < j → 0 < i → j-i ≤ d →
      HasDerivAt (fun t => h t j i) (ε^(d-(j-i))*uq j i) z)
    (hu : ∀ j i, i < j → 0 < i → j-i ≤ d →
      HasDerivAt (fun t => u t j i) (du j i) z)
    (hv : ∀ j i, i < j → 0 < i → j-i ≤ d →
      HasDerivAt (fun t => v t j i) (dv j i) z)
    (hw : ∀ j i, i < j → 0 < i → j-i ≤ d →
      HasDerivAt (fun t => w t j i) (dw j i) z)
    (ht : ∀ j ∈ Icc 1 k, HasDerivAt (fun t => u t j (j-1)) (du j (j-1)) z) :
    HasDerivAt
      (fun t => smoothCostPartial d k ε (A t) (β t) (h t) (u t) (v t) (w t))
      (smoothCostMixed k
        (retainedMatrix d ε (β z) (h z))
        (retainedMatrixPartial d ε (β z) (h z) (u z) (v z))
        (fun j i => ε^(d-1)*retainedMatrixPartial d ε (β z) (h z) uq vq j i)
        (retainedMatrixMixed d ε (β z) (h z) (u z) (v z)
          (fun j i => ε^d*vq j i) (fun j i => ε^(d-(j-i))*uq j i) du dv)
        (retainedSource d ε (A z) (h z))
        (retainedSourcePartial d ε (A z) (h z) (u z) (w z))
        (retainedSourceMixed d ε (A z) (h z) (u z) (w z)
          (fun j i => ε^d*wq j i) (fun j i => ε^(d-(j-i))*uq j i) du dw)
        (fun j => ε^(d-1)*smoothCorrectionPartial d ε (A z) (β z) (h z) uq vq wq j)
        (fun j => du j (j-1))) z := by
  let M t := retainedMatrix d ε (β t) (h t)
  let U t := retainedMatrixPartial d ε (β t) (h t) (u t) (v t)
  let b t := retainedSource d ε (A t) (h t)
  let g t := retainedSourcePartial d ε (A t) (h t) (u t) (w t)
  let V := fun j i => ε^(d-1)*retainedMatrixPartial d ε (β z) (h z) uq vq j i
  let W := retainedMatrixMixed d ε (β z) (h z) (u z) (v z)
    (fun j i => ε^d*vq j i) (fun j i => ε^(d-(j-i))*uq j i) du dv
  let H := retainedSourceMixed d ε (A z) (h z) (u z) (w z)
    (fun j i => ε^d*wq j i) (fun j i => ε^(d-(j-i))*uq j i) du dw
  have hm : ∀ j i, i<j → HasDerivAt (fun t => M t j i) (V j i) z := by
    intro j i hi
    by_cases E : 0 < i ∧ j-i ≤ d
    · simpa only [M,V,retainedMatrix,retainedMatrixPartial,retainedEntry,if_pos E] using
        lower_multiplier_derivative (show 1 ≤ j-i by omega) E.2
          (hb j i hi E.1 E.2) (hh j i hi E.1 E.2)
    · simpa only [M,V,retainedMatrix,retainedMatrixPartial,retainedEntry,if_neg E,mul_zero] using
        hasDerivAt_const z (0:ℝ)
  have hU : ∀ j i, i<j → HasDerivAt (fun t => U t j i) (W j i) z := by
    intro j i hi
    by_cases E : 0 < i ∧ j-i ≤ d
    · simpa only [U,W,retainedMatrixPartial,retainedMatrixMixed,retainedEntry,if_pos E] using
        lower_partial_derivative ε (j-i) (hb j i hi E.1 E.2) (hh j i hi E.1 E.2)
          (hu j i hi E.1 E.2) (hv j i hi E.1 E.2)
    · simpa only [U,W,retainedMatrixPartial,retainedMatrixMixed,retainedEntry,if_neg E] using
        hasDerivAt_const z (0:ℝ)
  have hg : ∀ j, HasDerivAt (fun t => g t j) (H j) z := by
    intro j
    unfold g H retainedSourcePartial retainedSourceMixed
    apply HasDerivAt.fun_sum
    intro i _
    by_cases E : 0 < i.val ∧ j-i.val ≤ d
    · simpa only [retainedEntry,if_pos E] using
        retained_quadratic_mixed (fun t => A t j i) (fun t => h t j i)
          (fun t => u t j i) (fun t => ε^(j-i.val)*w t j i) z
          (ε^d*wq j i) (ε^(d-(j-i.val))*uq j i) (du j i) (ε^(j-i.val)*dw j i)
          (ha j i i.isLt E.1 E.2) (hh j i i.isLt E.1 E.2)
          (hu j i i.isLt E.1 E.2) ((hw j i i.isLt E.1 E.2).const_mul _)
    · simpa only [retainedEntry,if_neg E] using hasDerivAt_const z (0:ℝ)
  have hy : ∀ j, HasDerivAt (fun t => triangularSolve (M t) (b t) j)
      (ε^(d-1)*smoothCorrectionPartial d ε (A z) (β z) (h z) uq vq wq j) z := by
    intro j
    exact smooth_correction_derivative ha hb hh j
  have hc := fun j => correction_mixed_derivative hm hU hy hg j
  unfold smoothCostPartial smoothCostMixed
  apply HasDerivAt.fun_sum
  intro j hj
  exact ((ht j hj).div_const 2).add (hc j)

/-- Exactly one retained lag reaches the active coordinate. -/
theorem retained_hessian_target (d p q j : ℕ) (hd : 1 ≤ d) (hp : d < p) :
    (∑ i : Fin j, retainedEntry d (fun j i =>
      (if j=q ∧ j-i=d then (1:ℝ) else 0)*(if j=p then 1 else 0)) j i) =
      (if j=p ∧ p=q then 1 else 0) := by
  by_cases H : j=p ∧ p=q
  · obtain ⟨rfl,rfl⟩ := H
    let i : Fin j := ⟨j-d, by omega⟩
    rw [sum_eq_single i]
    · simp [retainedEntry,i,show 0 < j-d by omega,show j-(j-d)=d by omega]
    · intro a _ ha
      have hn : j-a.val ≠ d := by
        intro he
        apply ha
        apply Fin.ext
        dsimp [i]
        have := a.isLt
        omega
      simp [retainedEntry,hn]
    · simp
  · rw [if_neg H]
    apply sum_eq_zero
    intro i _
    by_cases hj : j=p
    · have hq : j ≠ q := by intro e; exact H ⟨hj,hj.symm.trans e⟩
      simp [retainedEntry,hq]
    · simp [retainedEntry,hj]

theorem retained_source_hessian_error {α : Type*} (l : Filter α) (d p q : ℕ)
    (ε : α → ℝ) (A h u w da dh du dw : α → ℕ → ℕ → ℝ)
    (hd : 1 ≤ d) (hp : d < p) (he : Tendsto ε l (nhds 0))
    (bounds : ∀ j i, i < j → 0 < i → j-i ≤ d →
      ((fun z => A z j i-1) =O[l] ε) ∧
      ((fun z => h z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => u z j i-(if j=p then 1 else 0)) =O[l] ε) ∧
      ((fun z => w z j i) =O[l] fun _ => (1:ℝ)) ∧
      ((fun z => da z j i) =O[l] ε) ∧
      ((fun z => dh z j i-(if j=q ∧ j-i=d then 1 else 0)) =O[l] ε) ∧
      ((fun z => du z j i) =O[l] ε) ∧
      ((fun z => dw z j i) =O[l] fun _ => (1:ℝ))) (j : ℕ) :
    (fun z => retainedSourceMixed d (ε z) (A z) (h z) (u z) (w z)
        (da z) (dh z) (du z) (dw z) j - (if j=p ∧ p=q then 1 else 0)) =O[l] ε := by
  simpa only [retained_hessian_target d p q j hd hp] using
    retained_source_mixed_error l d p q ε A h u w da dh du dw he bounds j

end Coins
