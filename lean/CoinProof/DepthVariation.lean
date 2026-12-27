import CoinProof.DepthK
import CoinProof.DepthCenter

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

variable {α : Type*} {l : Filter α} {δ f g ε : α → ℝ}

theorem close_pair_inverse (a : ClosePair l δ f g) (hf : Tendsto f l (nhds 1))
    (hg : Tendsto g l (nhds 1)) :
    ClosePair l δ (fun z => (f z)⁻¹) (fun z => (g z)⁻¹) := by
  have b := (hf.inv₀ one_ne_zero).isBigO_one ℝ
  have c := (hg.inv₀ one_ne_zero).isBigO_one ℝ
  refine ⟨b,c,?_⟩
  have H := (a.diff.neg_left.mul b).mul c
  simp only [mul_one] at H
  apply H.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hf.eventually_ne one_ne_zero,hg.eventually_ne one_ne_zero] with z h₁ h₂
  field_simp
  ring

theorem close_pair_centered (hf : (fun z => f z-1) =O[l] ε)
    (hg : (fun z => g z-1) =O[l] ε)
    (he : ∀ᶠ z in l, ε z ≠ 0)
    (h : ClosePair l (fun z => ε z*δ z) f g) :
    ClosePair l δ (fun z => (f z-1)/ε z) (fun z => (g z-1)/ε z) := by
  have hi := isBigO_refl (fun z => (ε z)⁻¹) l
  have eq : (fun z => ε z*(ε z)⁻¹) =ᶠ[l] fun _ => (1:ℝ) := by
    filter_upwards [he] with z hz
    exact mul_inv_cancel₀ hz
  refine ⟨?_,?_,?_⟩
  · simpa only [div_eq_mul_inv] using (hf.mul hi).congr' Filter.EventuallyEq.rfl eq
  · simpa only [div_eq_mul_inv] using (hg.mul hi).congr' Filter.EventuallyEq.rfl eq
  · apply (h.diff.mul hi).congr'
    · filter_upwards with z
      ring_nf
    · filter_upwards [he] with z hz
      field_simp

theorem triangular_pair_bound (l : Filter α) (δ : α → ℝ)
    (M N : α → ℕ → ℕ → ℝ) (b c : α → ℕ → ℝ)
    (hm : ∀ j i, i < j → ClosePair l δ (fun z => M z j i) (fun z => N z j i))
    (hb : ∀ j, ClosePair l δ (fun z => b z j) (fun z => c z j)) (j : ℕ) :
    ClosePair l δ (fun z => triangularSolve (M z) (b z) j)
      (fun z => triangularSolve (N z) (c z) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have H (i : Fin j) := (hm j i i.isLt).mul (ih i i.isLt)
    have h₁ : (fun z => ∑ i : Fin j, M z j i*triangularSolve (M z) (b z) i)
        =O[l] fun _ => (1:ℝ) := IsBigO.sum fun i _ => (H i).left
    have h₂ : (fun z => ∑ i : Fin j, N z j i*triangularSolve (N z) (c z) i)
        =O[l] fun _ => (1:ℝ) := IsBigO.sum fun i _ => (H i).right
    have h₃ : (fun z => ∑ i : Fin j, (M z j i*triangularSolve (M z) (b z) i-
        N z j i*triangularSolve (N z) (c z) i)) =O[l] δ := IsBigO.sum fun i _ => (H i).diff
    constructor
    · convert (hb j).left.add h₁ using 1
      funext z; rw [triangularSolve]
    · convert (hb j).right.add h₂ using 1
      funext z; rw [triangularSolve]
    · convert (hb j).diff.add h₃ using 1
      funext z
      rw [triangularSolve.eq_1 (M z) (b z) j,triangularSolve.eq_1 (N z) (c z) j,
        sum_sub_distrib]
      ring

section Coin
variable (l : Filter α) (d : ℕ) (ε δ : α → ℝ)
    (a : α → ℕ → ℕ → ℝ) (x y : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i < j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hxy : ∀ j, ClosePair l δ (fun z => x z j) (fun z => y z j))

include he hε ha hxy in
theorem prefix_pair_bound (j : ℕ) :
    ClosePair l (fun z => ε z*δ z)
      (fun z => normalizedCoinPrefix d (a z) (ε z) (x z) j)
      (fun z => normalizedCoinPrefix d (a z) (ε z) (y z) j) := by
  apply triangular_pair_bound l _ (fun z => depthCoefficient d (a z) (ε z) (x z))
    (fun z => depthCoefficient d (a z) (ε z) (y z)) (fun _ k => if k=0 then (1:ℝ) else 0) (fun _ k => if k=0 then (1:ℝ) else 0)
  · intro k i hi
    have H : (fun z => a z k i) =O[l] fun _ => (1:ℝ) := by
      simpa only [sub_add_cancel] using ((ha k i hi).trans (he.isBigO_one ℝ)).add
        (isBigO_const_const (if i+1=k then (1:ℝ) else 0) one_ne_zero l)
    by_cases h : d < k ∧ i=k-d
    · simp only [depthCoefficient,if_pos h]
      have h₁ := (hε.trans (he.isBigO_one ℝ)).mul (hxy k).left
      have h₂ := (hε.trans (he.isBigO_one ℝ)).mul (hxy k).right
      simp only [one_mul] at h₁ h₂
      refine ⟨H.add h₁,H.add h₂,?_⟩
      simpa only [add_sub_add_left_eq_sub,mul_sub] using hε.mul (hxy k).diff
    · simp only [depthCoefficient,if_neg h,add_zero]
      exact ⟨H,H,by simp only [sub_self]; exact isBigO_zero _ _⟩
  · intro k
    have H := isBigO_const_const (if k=0 then (1:ℝ) else 0) (one_ne_zero : (1:ℝ) ≠ 0) l
    exact ⟨H,H,by simp only [sub_self]; exact isBigO_zero _ _⟩

include he hε ha hxy in
theorem weight_pair_bound (i j : ℕ) :
    ClosePair l (fun z => ε z*δ z)
      (fun z => prefixWeight d (a z) (ε z) (x z) i j)
      (fun z => prefixWeight d (a z) (ε z) (y z) i j) := by
  have H := prefix_pair_bound l d ε δ a x y he hε ha hxy
  have I := close_pair_inverse (H j)
    (normalized_prefix_tendsto_one l d ε a x he hε ha (fun k => (hxy k).left) j)
    (normalized_prefix_tendsto_one l d ε a y he hε ha (fun k => (hxy k).right) j)
  simpa only [prefixWeight,div_eq_mul_inv] using (H i).mul I

include he hε ha hxy in
theorem centered_quadratic_weight_variation (hn : ∀ᶠ z in l, ε z ≠ 0) (i j : ℕ) :
    ClosePair l δ
      (fun z => (quadraticWeight d (a z) (ε z) (x z) i j-1)/ε z)
      (fun z => (quadraticWeight d (a z) (ε z) (y z) i j-1)/ε z) := by
  apply close_pair_centered
    (quadratic_weight_estimates l d 0 0 i j ε a x he hε ha (fun k => (hxy k).left)).1
    (quadratic_weight_estimates l d 0 0 i j ε a y he hε ha (fun k => (hxy k).right)).1 hn
  have H := weight_pair_bound l d ε δ a x y he hε ha hxy i
  have R := H (i-1)
  apply (H j).mul
  exact ⟨R.left.sub (he.isBigO_one ℝ),R.right.sub (he.isBigO_one ℝ),
    by simpa only [sub_sub_sub_cancel_right] using R.diff⟩

end Coin

theorem close_pair_constant (l : Filter α) (δ : α → ℝ) (hf : f =O[l] fun _ => (1:ℝ)) :
    ClosePair l δ f f :=
  ⟨hf,hf,by simp only [sub_self]; exact isBigO_zero _ _⟩

theorem close_pair_rescale (h : ClosePair l (fun z => ε z*δ z) f g)
    (he : ε =O[l] fun _ => (1:ℝ)) : ClosePair l δ f g := by
  refine ⟨h.left,h.right,h.diff.trans ?_⟩
  simpa only [one_mul] using he.mul (isBigO_refl δ l)

theorem close_pair_add {u v : α → ℝ} (h : ClosePair l δ f g) (k : ClosePair l δ u v) :
    ClosePair l δ (fun z => f z+u z) (fun z => g z+v z) := by
  refine ⟨h.left.add k.left,h.right.add k.right,?_⟩
  convert h.diff.add k.diff using 1
  funext z; ring

theorem close_pair_sum {ι : Type*} (s : Finset ι) (a b : α → ι → ℝ)
    (h : ∀ i ∈ s, ClosePair l δ (fun z => a z i) (fun z => b z i)) :
    ClosePair l δ (fun z => ∑ i ∈ s, a z i) (fun z => ∑ i ∈ s, b z i) := by
  refine ⟨IsBigO.sum fun i hi => (h i hi).left, IsBigO.sum fun i hi => (h i hi).right,?_⟩
  simp only [← sum_sub_distrib]
  exact IsBigO.sum fun i hi => (h i hi).diff

theorem smooth_correction_variation (l : Filter α) (d : ℕ) (ε δ : α → ℝ)
    (A B h A' B' h' : α → ℕ → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0))
    (bounds : ∀ j i : ℕ, i < j → 0 < i → j-i ≤ d →
      ClosePair l δ (fun z => A z j i) (fun z => A' z j i) ∧
      ClosePair l δ (fun z => B z j i) (fun z => B' z j i) ∧
      ClosePair l δ (fun z => h z j i) (fun z => h' z j i)) (j : ℕ) :
    ClosePair l δ (fun z => smoothCorrection d (ε z) (A z) (B z) (h z) j)
      (fun z => smoothCorrection d (ε z) (A' z) (B' z) (h' z) j) := by
  have C (r : ℕ) := close_pair_constant l δ ((he.pow r).isBigO_one ℝ).neg_left
  have Z : ClosePair l δ (fun _ => 0) (fun _ => 0) := close_pair_constant l δ (isBigO_zero _ _)
  apply triangular_pair_bound l δ
    (fun z => retainedMatrix d (ε z) (B z) (h z))
    (fun z => retainedMatrix d (ε z) (B' z) (h' z))
    (fun z => retainedSource d (ε z) (A z) (h z))
    (fun z => retainedSource d (ε z) (A' z) (h' z))
  · intro k i hi
    by_cases H : 0 < i ∧ k-i ≤ d
    · obtain ⟨_,hb,hh⟩ := bounds k i hi H.1 H.2
      simpa only [retainedMatrix,retainedEntry,if_pos H,lowerMultiplier] using
        ((C (k-i)).mul hb).mul hh
    · simpa only [retainedMatrix,retainedEntry,if_neg H] using Z
  · intro k
    unfold retainedSource
    apply close_pair_sum
    intro i _
    by_cases H : 0 < i.val ∧ k-i.val ≤ d
    · obtain ⟨ha,_,hh⟩ := bounds k i i.isLt H.1 H.2
      have half := close_pair_constant l δ
        (isBigO_const_const ((2:ℝ)⁻¹) (one_ne_zero : (1:ℝ) ≠ 0) l)
      simpa only [retainedEntry,if_pos H,div_eq_mul_inv] using
        ((((C (k-i.val-1)).mul ha).mul hh.phase).mul half)
    · simpa only [retainedEntry,if_neg H] using Z

theorem active_fraction_variation (l : Filter α) (d j : ℕ) (ε δ : α → ℝ)
    (a : α → ℕ → ℕ → ℝ) (digits x y : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i < j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hxy : ∀ j, ClosePair l δ (fun z => x z j) (fun z => y z j))
    (hd : ∀ i, (fun z => digits z i) =O[l] fun _ => (1:ℝ)) (r : ℕ) :
    ClosePair l δ (fun z => activeFraction d j (a z) (ε z) (digits z) (x z) r)
      (fun z => activeFraction d j (a z) (ε z) (digits z) (y z) r) := by
  induction r with
  | zero => exact hxy j
  | succ r ih =>
    let i := j-d+r+1
    have H := close_pair_rescale (weight_pair_bound l d ε δ a x y he hε ha hxy i (i-1))
      (he.isBigO_one ℝ)
    have R (u : α → ℕ → ℝ) (hu : ∀ k, (fun z => u z k) =O[l] fun _ => (1:ℝ)) :
        Tendsto (fun z => prefixWeight d (a z) (ε z) (u z) i (i-1)) l (nhds 1) := by
      have hh := (prefix_weight_estimates l d 0 0 i (i-1) ε a u he hε ha hu).1.trans_tendsto he
      simpa only [zero_add,sub_add_cancel] using hh.add (tendsto_const_nhds (x := (1:ℝ)))
    have V := close_pair_inverse H (R x (fun k => (hxy k).left)) (R y (fun k => (hxy k).right))
    have U := close_pair_add (close_pair_constant l δ (hd r))
      ((close_pair_constant l δ (he.isBigO_one ℝ)).mul ih)
    simpa only [activeFraction,earlierFraction,columnRatios,normalizedCoinRatio,
      prefixWeight,i,div_eq_mul_inv] using U.mul V

def interpolatedK (d i j : ℕ) (ε : ℝ) (a : ℕ → ℕ → ℝ)
    (x : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (u y : ℝ) :=
  let A := fun j i => quadraticWeight d a ε x i j
  let B := fun j i => prefixWeight d a ε x i j
  smoothKTerm ((A j i-1)/ε) (B j i) (smoothCorrection d ε A B h i) u
    (B j (j-1)*h j (j-1)) y

/-- Stability of the complete interpolated coefficient for paired bounded
coordinates. The retained fractions and the two next phases are compared
at the same modulus. No derivative of a fractional part is used. -/
theorem interpolated_K_variation (l : Filter α) (d i j : ℕ) (ε δ : α → ℝ)
    (a : α → ℕ → ℕ → ℝ) (x y : α → ℕ → ℝ) (h h' : α → ℕ → ℕ → ℝ)
    (u u' v v' : α → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (hn : ∀ᶠ z in l, ε z ≠ 0)
    (ha : ∀ j i, i < j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hxy : ∀ j, ClosePair l δ (fun z => x z j) (fun z => y z j))
    (hf : ∀ k r, r < k → 0 < r → k-r ≤ d →
      ClosePair l δ (fun z => h z k r) (fun z => h' z k r))
    (ht : ClosePair l δ (fun z => h z j (j-1)) (fun z => h' z j (j-1)))
    (hu : ClosePair l δ u u') (hv : ClosePair l δ v v') :
    (fun z => interpolatedK d i j (ε z) (a z) (x z) (h z) (u z) (v z) -
      interpolatedK d i j (ε z) (a z) (y z) (h' z) (u' z) (v' z)) =O[l] δ := by
  let A (t : α → ℕ → ℝ) z k r := quadraticWeight d (a z) (ε z) (t z) r k
  let B (t : α → ℕ → ℝ) z k r := prefixWeight d (a z) (ε z) (t z) r k
  have H (r k : ℕ) := close_pair_rescale (weight_pair_bound l d ε δ a x y he hε ha hxy r k)
    (he.isBigO_one ℝ)
  have he' := close_pair_constant l δ (he.isBigO_one ℝ).neg_left
  have G (r k : ℕ) : ClosePair l δ (fun z => A x z k r) (fun z => A y z k r) := by
    simpa only [A,quadraticWeight,sub_eq_add_neg] using
      (H r k).mul (close_pair_add (H r (r-1)) he')
  have E := smooth_correction_variation l d ε δ (A x) (B x) h (A y) (B y) h' he
    (fun k r h₁ h₂ h₃ => ⟨G r k,H r k,hf k r h₁ h₂ h₃⟩) i
  exact smooth_K_variation (centered_quadratic_weight_variation l d ε δ a x y he hε ha hxy hn i j)
    (H i j) E hu ((H (j-1) j).mul ht) hv

end Coins
