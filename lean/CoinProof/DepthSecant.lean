import CoinProof.DepthBand

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- Two-point difference of the endpoint residual C at prefix j. -/
def endpointDiff (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x y : ℕ → ℝ) (j : ℕ) :=
  (normalizedCoinPrefix d a ε x j-normalizedCoinPrefix d a ε y j)/ε^d

private theorem endpoint_diff_step {d : ℕ} (hd : 1 ≤ d)
    (a : ℕ → ℕ → ℝ) {ε : ℝ} (he : ε ≠ 0) (x y : ℕ → ℝ) (j : ℕ) :
    endpointDiff d a ε x y j =
      (∑ i : Fin j, depthCoefficient d a ε x j i*endpointDiff d a ε x y i) +
      (if d < j then (x j-y j)*normalizedCoinPrefix d a ε y (j-d) else 0) := by
  let s := normalizedCoinPrefix d a ε y
  have eq (i : Fin j) :
      (depthCoefficient d a ε x j i*normalizedCoinPrefix d a ε x i-
        depthCoefficient d a ε y j i*s i.val)/ε^d =
      depthCoefficient d a ε x j i*endpointDiff d a ε x y i+
      if d < j ∧ i.val=j-d then (x j-y j)*s (j-d) else 0 := by
    unfold endpointDiff depthCoefficient
    by_cases h : d < j ∧ i.val=j-d
    · simp only [h.1,s,h.2,and_self,if_true]
      field_simp
      ring
    · simp only [if_neg h,s]
      ring
  have src : (∑ i : Fin j, if d < j ∧ i.val=j-d then (x j-y j)*s (j-d) else 0) =
      if d < j then (x j-y j)*s (j-d) else 0 := by
    by_cases h : d < j
    · let i : Fin j := ⟨j-d,by omega⟩
      rw [sum_eq_single i]
      · simp [i,h]
      · intro t _ hn
        exact if_neg fun ht => hn (Fin.ext ht.2)
      · simp
    · simp [h]
  have H := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  simp only [div_eq_mul_inv] at H
  rw [← sum_mul,← div_eq_mul_inv,sum_sub_distrib,sum_add_distrib,src] at H
  conv_lhs =>
    unfold endpointDiff normalizedCoinPrefix
    rw [triangularSolve,triangularSolve.eq_1 (depthCoefficient d a ε y) _ j,add_sub_add_left_eq_sub]
  exact H

/-- A uniform two-point estimate, with an arbitrary scale δ for the
coordinate changes. In particular it applies at δ=1, ε and ε². -/
theorem endpoint_secant {α : Type*} (l : Filter α) {d : ℕ} (hd : 1 ≤ d)
    (ε δ : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x y : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hn : ∀ᶠ z in l, ε z ≠ 0)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hxy : ∀ j, ClosePair l δ (fun z => x z j) (fun z => y z j)) (k : ℕ) :
    (fun z => endpointDiff d (a z) (ε z) (x z) (y z) k-
      ∑ j ∈ Ico (d+1) (k+1), (x z j-y z j)) =O[l] fun z => ε z*δ z := by
  let u z := endpointDiff d (a z) (ε z) (x z) (y z)
  let s z := normalizedCoinPrefix d (a z) (ε z) (y z)
  let M z := depthCoefficient d (a z) (ε z) (x z)
  let m (j i : ℕ) : ℝ := if i+1=j then 1 else 0
  let v z j := ∑ t ∈ Ico (d+1) (j+1), (x z t-y z t)
  have eb := he.isBigO_one ℝ
  have ed : (fun z => ε z^d) =O[l] ε := by
    apply small_power l ε _ hd
    filter_upwards [he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))] with z hz
    simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  have hs (j : ℕ) : (fun z => s z j-1) =O[l] ε :=
    normalized_coin_prefix_error l d ε a y eb ed ha (fun i => (hxy i).right) j
  have hm (j i : ℕ) (hi : i < j) : (fun z => M z j i-m j i) =O[l] ε := by
    by_cases h : d < j ∧ i=j-d
    · have h' := (ha j i hi).add (by simpa only [mul_one] using ed.mul (hxy j).left :
          (fun z => ε z^d*x z j) =O[l] ε)
      convert h' using 1
      funext z
      simp only [M,m,depthCoefficient,if_pos h]
      ring
    · simpa only [M,m,depthCoefficient,if_neg h,add_zero] using ha j i hi
  have step (z : α) (j : ℕ) :
      v z j = (∑ i : Fin j, m j i*v z i) + if d < j then x z j-y z j else 0 := by
    cases j with
    | zero => simp [v]
    | succ j =>
      rw [sum_eq_single (Fin.last j)]
      · simp only [m,Fin.val_last,if_true,one_mul]
        by_cases hj : d < j+1
        · simp only [v,if_pos hj,sum_Ico_succ_top (show d+1 ≤ j+1 by omega)]
        · simp only [v,if_neg hj,Ico_eq_empty_of_le (by omega : j+1+1 ≤ d+1),
            Ico_eq_empty_of_le (by omega : j+1 ≤ d+1),sum_empty,add_zero]
      · intro i _ hi
        have h : i.val+1 ≠ j+1 := fun e => hi (Fin.ext (Nat.succ.inj e))
        simp only [m,if_neg h,zero_mul]
      · simp
  change (fun z => u z k-v z k) =O[l] _
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prod (i : Fin k) :
        (fun z => M z k i*u z i-m k i*v z i) =O[l] fun z => ε z*δ z := by
      have hb : (fun z => M z k i) =O[l] fun _ => (1:ℝ) := by
        simpa only [sub_add_cancel] using ((hm k i i.isLt).trans eb).add
          (isBigO_const_const (m k i) one_ne_zero l)
      have hv : (fun z => v z i) =O[l] δ := IsBigO.sum fun j _ => (hxy j).diff
      have h₁ := hb.mul (ih i i.isLt)
      simp only [one_mul] at h₁
      convert h₁.add ((hm k i i.isLt).mul hv) using 1
      funext z; ring
    have src : (fun z => (if d < k then (x z k-y z k)*s z (k-d) else 0)-
        (if d < k then x z k-y z k else 0)) =O[l] fun z => ε z*δ z := by
      by_cases h : d < k
      · convert (hs (k-d)).mul (hxy k).diff using 1
        funext z; simp only [if_pos h]; ring
      · simp only [if_neg h,sub_self]
        exact isBigO_zero _ _
    have H := (IsBigO.sum (s := univ) (fun i _ => prod i)).add src
    apply H.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hn] with z hz
    rw [step z k,show u z k = _ from endpoint_diff_step hd (a z) hz (x z) (y z) k,
      sum_sub_distrib]
    dsimp only [u,M,s]
    ring

/-- The common leading terms cancel between A and T C. This gives
O(δ) for the unnormalized mass along two exact endpoint solutions,
including δ=ε² for the second construction of deeper phases. -/
theorem mass_endpoint_cancellation {α : Type*} (l : Filter α) {d : ℕ} (hd : 1 ≤ d)
    (ε δ : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x y : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hn : ∀ᶠ z in l, ε z ≠ 0)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hxy : ∀ j, ClosePair l δ (fun z => x z j) (fun z => y z j)) (k : ℕ) :
    (fun z => (normalizedPhaseMass d k (a z) (ε z) (x z)-
      normalizedPhaseMass d k (a z) (ε z) (y z)-
      endpointDiff d (a z) (ε z) (x z) (y z) k)/ε z) =O[l] δ := by
  let R (u : α → ℕ → ℝ) z i := normalizedCoinRatio d (a z) (ε z) (u z) i
  have ed : (fun z => ε z^d) =O[l] ε := by
    apply small_power l ε _ hd
    filter_upwards [he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))] with z hz
    simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  have piece (j : ℕ) :
      (fun z => x z j*R x z (j-d)-y z j*R y z (j-d)-(x z j-y z j))
        =O[l] fun z => ε z*δ z := by
    have h₁ : (fun z => R x z (j-d)-1) =O[l] ε :=
      (prefix_weight_estimates l d j j (j-d) (j-d-1) ε a x he ed ha
        (fun i => (hxy i).left)).1
    have h₂ : (fun z => R x z (j-d)-R y z (j-d)) =O[l] fun z => ε z*δ z :=
      (weight_pair_bound l d ε δ a x y he ed ha hxy (j-d) (j-d-1)).diff
    have h₃ := h₂.mul (hxy j).right
    simp only [mul_one] at h₃
    convert (h₁.mul (hxy j).diff).add h₃ using 1
    funext z; ring
  have h := (IsBigO.sum (s := Ico (d+1) (k+1)) (fun j _ => piece j)).sub
    (endpoint_secant l hd ε δ a x y he hn ha hxy k)
  apply (h.mul (isBigO_refl (fun z => (ε z)⁻¹) l)).congr'
  · filter_upwards with z
    simp only [normalizedPhaseMass,R,sum_sub_distrib,div_eq_mul_inv]
    ring
  · filter_upwards [hn] with z hz
    field_simp

end Coins
