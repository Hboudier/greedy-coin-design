import CoinProof.DepthAlignment

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

theorem indexed_layer_squares (c : ℕ → ℕ) (d k : ℕ) (φ : ℝ) :
    layerSquares d φ (rowCoins c k) (c (k+1)) =
      ∑ j ∈ Ico (d+2) (k+2), (actualPhase c j (j-d-1)-φ)^2/2 := by
  induction k with
  | zero =>
    rw [Ico_eq_empty_of_le (by omega : 0+2 ≤ d+2)]
    simp [layerSquares,rowCoins]
  | succ k ih =>
    rw [rowCoins,layerSquares,row_coins_length,ih]
    by_cases h : d ≤ k
    · rw [if_pos h,sum_Ico_succ_top (show d+2 ≤ k+2 by omega),add_comm]
      congr 1
      unfold actualPhase
      rw [show k+1+1-(k+1+1-d-1)-1=d by omega]
      rfl
    · rw [if_neg h,Ico_eq_empty_of_le (by omega : k+2 ≤ d+2),
        Ico_eq_empty_of_le (by omega : k+1+2 ≤ d+2)]
      simp

private theorem squares_estimate {α : Type*} (l : Filter α) (C : α → ℕ → ℕ)
    (T φ : α → ℝ) {d k : ℕ} (hk : d+3 ≤ k)
    (ht : Tendsto T l atTop)
    (near : ∀ j ∈ Ico (d+2) (k+1),
      (fun z => actualPhase (C z) j (j-d-1)-φ z) =O[l] fun z => (T z)⁻¹) :
    (fun z => T z*layerSquares d (φ z) (rowCoins (C z) (k-1)) (C z k)) =O[l]
      fun z => (T z)⁻¹ := by
  have H (z : α) : layerSquares d (φ z) (rowCoins (C z) (k-1)) (C z k) =
      ∑ j ∈ Ico (d+2) (k+1), (actualPhase (C z) j (j-d-1)-φ z)^2/2 := by
    simpa only [show k-1+2=k+1 by omega,show k-1+1=k by omega] using
      indexed_layer_squares (C z) d (k-1) (φ z)
  simp_rw [H,mul_sum]
  apply IsBigO.sum
  intro j hj
  have h := near j hj
  apply ((isBigO_refl T l).mul ((h.mul h).const_mul_left (1/2:ℝ))).congr'
  · filter_upwards with z
    ring
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with z hz
    field_simp

/-- All conclusions needed of a competitor before comparing its cost. -/
structure RealizedRow (c C : ℕ → ℕ) (d k : ℕ) (T D : ℝ) (q : ℕ → ℕ → ℕ) : Prop where
  fixed : ∀ i ≤ d, C i=c i
  endpoint : C k=c k
  valid : Valid (rowCoins C (k-1)) (c k)
  band : RatioBand C T (D+2)
  all : All (Band T (D+2)) (rowCoins C (k-1)) (c k)
  digits : ∀ j, d < j → j ≤ k → ∀ i ≤ d, prescribedDigits C j (i+1)=(q j i:ℝ)

private theorem realized_of_prepared {c C : ℕ → ℕ} {d k : ℕ} {q : ℕ → ℕ → ℕ}
    {T D φ : ℝ} {ψ : ℕ → ℝ} (hd : 1 ≤ d) (hk : d < k)
    (h : PreparedRow c C d k q T D φ ψ) (H : RatioBand c T D)
    (ht : 2*(D+2) ≤ T) (hD : 0 ≤ D)
    (hv : Valid (rowCoins C (k-1)) (c k))
    (dig : ∀ j, d < j → j ≤ k → ∀ i ≤ d, prescribedDigits C j (i+1)=(q j i:ℝ)) :
    RealizedRow c C d k T D q := by
  have hB := realized_ratio_band hd hk h H ht hD (dig k hk le_rfl 0 (Nat.zero_le _))
  have a := indexed_band_all hB (k-1)
  rw [show k-1+1=k by omega,h.endpoint] at a
  exact ⟨h.fixed,h.endpoint,hv,hB,a,dig⟩

private theorem shared_realizations {c B C : ℕ → ℕ} {d k : ℕ} {q : ℕ → ℕ → ℕ}
    {T D : ℝ} (h : RealizedRow c C d k T D q) (g : RealizedRow c B d k T D q)
    (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ k) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ d+1) :
    prescribedDigits C j r=prescribedDigits B j r := by
  by_cases t : d < j
  · simpa only [Nat.sub_add_cancel hr] using
      (h.digits j t hj (r-1) (by omega)).trans (g.digits j t hj (r-1) (by omega)).symm
  have eq (i : ℕ) (hi : i ≤ j) := (h.fixed i (by omega)).trans (g.fixed i (by omega)).symm
  rw [prescribedDigits,passed_prefix_eq eq,eq (j-r) (by omega),prescribedDigits]

private theorem half_score_lower {s θ W : ℝ} (hs : 0 < s)
    (target : s*periodicP θ=s/4-intDistance (W-s/2)^2/s) :
    s/4-1/(4*s) ≤ s*periodicP θ := by
  have h : intDistance (W-s/2) ≤ 1/2 := abs_sub_round _
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [target,show 1/(4*s)=((1/2:ℝ)^2)/s by ring]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hh hs.le) _

/-- Two realizations of the same tested row. The second keeps the exact
endpoint, the old digits, and the next digits. Its deeper loss is bounded
by 1/(8s) plus O(1/T), including s=1. -/
theorem aligned_row_competitor {α : Type*} (l : Filter α) {d k : ℕ}
    (hd : 1 ≤ d) (hk : d+3 ≤ k) (c : α → ℕ → ℕ) (q : α → ℕ → ℕ → ℕ)
    (T : α → ℝ) {D δ M : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hM : 0 ≤ M) (ht : Tendsto T l atTop)
    (input : ∀ᶠ z in l, TestedRow (c z) d k (T z) D δ M (q z)) :
    let φ z := searchPhase (c z) d k (T z) (q z)
    let s : ℝ := ↑(k-(d+2):ℕ)
    ∃ (C : α → ℕ → ℕ) (e : α → ℝ),
      (∀ᶠ z in l, RealizedRow (c z) (C z) d k (T z) D (q z) ∧
        s/8-1/(8*s)-e z ≤ phaseHalfSum (d+1) (rowCoins (C z) (k-1)) (c z k)) ∧
      (e =O[l] fun z => (T z)⁻¹) ∧
      ((fun z => T z*layerSquares d (φ z) (rowCoins (C z) (k-1)) (c z k)) =O[l]
        fun z => (T z)⁻¹) ∧
      ∀ j ∈ Ico (d+2) (k+1),
        (fun z => actualPhase (C z) j (j-d-1)-φ z) =O[l] fun z => (T z)⁻¹ := by
  let s : ℝ := ↑(k-(d+2):ℕ)
  let m : ℝ := ↑(k-(d+3):ℕ)
  have size : 0 < k-(d+2) := by omega
  have hs : 0 < s := by unfold s; exact_mod_cast size
  have large := ht.eventually (eventually_ge_atTop (2*(D+2)))
  obtain ⟨B,hB,nB⟩ := simultaneous_row_realization l hd hk c q T (fun _ _ => 0)
    hD hδ hM ht input
  let W z := deeperMass (B z) d k
  choose θ hθ using fun z => periodic_phase_attain size (W z)
  obtain ⟨C,hC,nC⟩ := simultaneous_row_realization l hd hk c q T (fun z _ => θ z)
    hD hδ hM ht input
  have pair : ∀ᶠ z in l, RealizedRow (c z) (B z) d k (T z) D (q z) ∧
      RealizedRow (c z) (C z) d k (T z) D (q z) := by
    filter_upwards [input,large,hB,hC] with z h t u v
    exact ⟨realized_of_prepared hd (by omega) u.1 h.band t hD u.2.1 u.2.2,
      realized_of_prepared hd (by omega) v.1 h.band t hD v.2.1 v.2.2⟩
  have stable := deeper_mass_stability l B C T (d := d) (k := k) ht
    (pair.mono fun _ h => ⟨h.1.band,h.2.band⟩)
    (pair.mono fun _ h => ⟨h.2.endpoint.trans h.1.endpoint.symm,shared_realizations h.2 h.1⟩)
    (fun j hj => by simpa only [sub_sub_sub_cancel_right] using (nC j hj).sub (nB j hj))
  let e z := (|deeperMass (C z) d k-W z|+2*m*(1/(T z-D-1)))/2
  have error : e =O[l] fun z => (T z)⁻¹ := by
    have div : (fun z => 1/(T z-D-1)) =O[l] fun z => (T z)⁻¹ := by
      apply IsBigO.of_bound 2
      filter_upwards [large] with z t
      have hp : 0 < T z := by linarith
      have h : 0 < T z-D-1 := by linarith
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (inv_pos.mpr hp),
        ← div_eq_mul_inv,div_le_div_iff₀ h hp]
      linarith
    have abs : (fun z => |deeperMass (C z) d k-W z|) =O[l] fun z => (T z)⁻¹ := by
      simpa only [Real.norm_eq_abs] using stable.norm_left
    convert (abs.add (div.const_mul_left (2*m))).const_mul_left (1/2:ℝ) using 1
    funext z; unfold e; ring
  refine ⟨C,e,?_,error,?_,nC⟩
  · filter_upwards [pair,hC] with z h t
    have hc := h.2.band
    have h₁ := aligned_score_error hc.unit hc.pos hk (hθ z).1
      (e := 1/(T z-D-1)) (by
        intro j hj
        have H := t.1.deep j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
        simpa only [nextArgument,actualActive,show j-(d+1)=j-d-1 by omega] using H)
    rw [h.2.endpoint] at h₁
    have h₂ := half_score_lower hs (hθ z).2.1
    refine ⟨h.2,?_⟩
    change s/8-1/(8*s)-e z ≤ _
    rw [show 1/(8*s)=1/(4*s)/2 by ring]
    unfold e m
    unfold s at *
    linarith only [h₂,(abs_le.mp h₁).1]
  · apply (squares_estimate l C T _ hk ht nC).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [pair] with z h
    rw [h.2.endpoint]

end Coins
