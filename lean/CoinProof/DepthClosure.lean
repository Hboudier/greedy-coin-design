import CoinProof.DepthTrial

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

def diagonalMass (c : ℕ → ℕ) (d k : ℕ) (ε b : ℝ) :=
  normalizedPhaseMass d k (actualCoefficients c d ε) ε (fun _ => b)/ε

def rowSum (q : ℕ → ℕ → ℕ) (d k : ℕ) :=
  ∑ j ∈ Ico (d+1) (k+1), (q j d:ℝ)

/-- The target in the last column may be used before its digit is known.
The difference C(trial)−C(diagonal), divided by ε, is O(ε) by the mass
identity and cancellation. The exact trial endpoint therefore controls
the signed provisional phase, without assuming endpoint admissibility. -/
theorem closing_phase_estimate {α : Type*} (l : Filter α) {d k : ℕ}
    (hd : 1 ≤ d) (hk : d+3 ≤ k) (c C : α → ℕ → ℕ) (q : α → ℕ → ℕ → ℕ)
    (T b φ : α → ℝ) {D M : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M)
    (he : Tendsto (fun z => (T z)⁻¹) l (nhds 0))
    (band : ∀ᶠ z in l, 2*(D+2) ≤ T z ∧ RatioBand (c z) (T z) D)
    (trial : ∀ᶠ z in l, TrialRow (c z) (C z) d k (q z))
    (hb : ∀ᶠ z in l, 0 ≤ b z ∧ b z ≤ 1) (hφ : ∀ᶠ z in l, 0 ≤ φ z ∧ φ z ≤ 1)
    (near : ∀ᶠ z in l, ∀ j, d < j → j ≤ k → |(q z j d:ℝ)-b z*T z| ≤ M)
    (free : ∀ j ∈ Ico (d+2) k,
      (fun z => actualPhase (C z) j (j-d-1)-φ z) =O[l] fun z => (T z)⁻¹)
    (target : ∀ᶠ z in l, diagonalMass (c z) d k (T z)⁻¹ (b z) =
      rowSum (q z) d k+((k-(d+1):ℕ):ℝ)*φ z)
    (res : (fun z => diagonalResidual d k (actualCoefficients (c z) d (T z)⁻¹) (T z)⁻¹
        (actualActive (c z) d) (b z)) =O[l] fun z => ((T z)⁻¹)^3) :
    (fun z => provisionalPhase (C z) (q z k) k d-φ z) =O[l] fun z => (T z)⁻¹ := by
  let ε z := (T z)⁻¹
  let a z := actualCoefficients (c z) d (ε z)
  let x z := trialPoint d k (C z) (q z) (b z) (φ z)
  let y (z : α) (_ : ℕ) := b z
  let S z := normalizedCoinPrefix d (a z) (ε z) (x z) (k-d-1)
  have EB : ∀ᶠ z in l, 1 ≤ T z ∧ RatioBand (c z) (T z) D := by
    filter_upwards [band] with z h
    exact ⟨by linarith [h.1],h.2⟩
  have hn : ∀ᶠ z in l, ε z ≠ 0 := by
    filter_upwards [EB] with z h
    exact inv_ne_zero (show T z ≠ 0 by linarith [h.1])
  have ha := (band_interpolation_inputs l c T hd EB).1
  have bound : b =O[l] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound 1
    filter_upwards [hb] with z h
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1,abs_one,one_mul] using h.2
  have pair (j : ℕ) : ClosePair l ε (fun z => x z j) (fun z => y z j) := by
    have e : (fun z => x z j-b z) =O[l] ε := by
      apply IsBigO.of_bound (2*(M+D+3))
      filter_upwards [band,trial,hb,hφ,near] with z hz h u v w
      have ht : 0 < T z := by linarith [hz.1]
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < ε z from inv_pos.mpr ht)]
      exact trial_point_bound h hz.2 hd hz.1 hD u v hM w j
    refine ⟨?_,bound,e⟩
    simpa only [sub_add_cancel] using (e.trans (he.isBigO_one ℝ)).add bound
  have ed : (fun z => ε z^d) =O[l] ε := by
    apply small_power l ε _ hd
    filter_upwards [he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))] with z hz
    simpa [Real.dist_eq,ε] using (le_of_lt (Metric.mem_ball.mp hz))
  have hs : Tendsto S l (nhds 1) :=
    normalized_prefix_tendsto_one l d ε a x he ed ha (fun i => (pair i).left) _
  have canc := mass_endpoint_cancellation l hd ε ε a x y he hn ha pair k
  have mass : (fun z => normalizedPhaseMass d k (a z) (ε z) (x z)/ε z-
      normalizedPhaseMass d k (a z) (ε z) (y z)/ε z) =O[l] ε := by
    apply (IsBigO.sum free).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [trial,EB,hn,target] with z h hz hε ht
    exact (trial_mass_error h hz.2.unit hd hk hε (b z) (φ z) _ ht).symm
  have diag : (fun z => diagonalResidual d k (a z) (ε z) (actualActive (c z) d) (b z)/ε z)
      =O[l] ε := by
    have h₂ : (fun z => ε z^2) =O[l] ε := by
      simpa only [pow_two,mul_one] using (isBigO_refl ε l).mul (he.isBigO_one ℝ)
    apply IsBigO.trans _ h₂
    apply (res.mul (isBigO_refl (fun z => (ε z)⁻¹) l)).congr'
    · filter_upwards with z
      exact (div_eq_mul_inv _ _).symm
    · filter_upwards [hn] with z hz
      change ε z^3*(ε z)⁻¹=ε z^2
      field_simp
  have h := (((mass.sub canc).add diag).mul ((hs.inv₀ one_ne_zero).isBigO_one ℝ)).neg_left
  simp only [mul_one] at h
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [trial,EB,hn,hs.eventually_ne one_ne_zero] with z tr hz hε hS
  have e : endpointDiff d (a z) (ε z) (x z) (y z) k+
      diagonalResidual d k (a z) (ε z) (actualActive (c z) d) (b z) =
      ε z*S z*(φ z-provisionalPhase (C z) (q z k) k d) := by
    have ep : S z = (C z (k-d-1):ℝ)*ε z^(k-d-1) := trial_prefix tr hz.2.unit hd _ _ _ (by omega)
    rw [ep,← trial_endpoint tr hz.2.unit hz.2.pos hd (by omega) hε]
    dsimp only [diagonalResidual,endpointDiff,x,y,a]
    ring
  generalize normalizedPhaseMass d k (a z) (ε z) (x z)=X
  generalize normalizedPhaseMass d k (a z) (ε z) (y z)=Y
  rw [← sub_div,← sub_div,sub_sub_cancel,← add_div,e]
  field_simp
  ring

end Coins
