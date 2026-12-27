import CoinProof.NestedRealization
import CoinProof.DepthComparison

noncomputable section
namespace Coins
open Finset

/-- An exact quadratic expansion around a phase center, even when the
center is not the mean of the phases. -/
theorem phase_expand {m : ℕ} (f : Fin m → ℝ) (θ z : ℝ)
    (sum : ∑ j,(f j-θ)=z) :
    ∑ j,P (f j) = (m:ℝ)*P θ+(1-2*θ)*z-∑ j,(f j-θ)^2 := by
  have he : ∀ j, P (f j)=P θ+(1-2*θ)*(f j-θ)-(f j-θ)^2 := by
    intro j
    unfold P
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Algebra of the reduced third-order objective. The four aggregate
errors are the product constraint, quadratic energy, adjacent phase
coefficient, and nested weighted phase sum. No approximation is hidden
inside this identity. Here the adjacent aggregate need not already be the limiting
coefficient. The error decomposition allows separate uniform bounds. -/
theorem reduced_identity_general {m : ℕ} (r t θ z E X C C₀ B V Q J G W : ℝ)
    (f : Fin m → ℝ) (sum : ∑ j,(f j-θ)=z) (ht : t ≠ 0)
    (hQ : Q=V+(m:ℝ)*P θ/2-(∑ j,P (f j))/2+(X/4-C/2+B/2-W/2)/t)
    (hJ : J=θ*E/2-C₀/2+r*θ*P θ/2-G/2) :
    t*(Q-V)-J =
      t/2*(∑ j,(f j-θ)^2)+(G-W)/2+
      (X-E)/4-(1-2*θ)*(t*z-E/2)/2+
      (C₀-C)/2+(B-r*θ*P θ)/2 := by
  rw [hQ,hJ,phase_expand f θ z sum]
  field_simp
  ring

/-- The nested phase sum is bounded by the phase maximum at an
approximate argument, with an explicit uniform Lipschitz loss. -/
theorem nested_phase_upper {r : ℕ} (hr : 0 < r) (u : Fin r → ℝ)
    (S δ : ℝ) (h : ∃ z : ℤ, |(∑ i,u i)-S-z| ≤ δ) :
    ∑ i,periodicP (u i) ≤ phaseMaximum r S+δ/r := by
  obtain ⟨z,hz⟩ := h
  have hp : (0:ℝ)<r := by exact_mod_cast hr
  let W := (∑ i,u i)-(z:ℝ)
  have hc : ∃ a : ℤ, ∑ i,u i = W+a := ⟨z,by unfold W; ring⟩
  have hm := periodic_phase_bound hr u W hc
  change _ ≤ phaseMaximum r W at hm
  have hh := phaseMaximum_lipschitz hp W S
  have hd : |W-S| ≤ δ := by
    unfold W
    rw [show (∑ i,u i)-(z:ℝ)-S=(∑ i,u i)-S-z by ring]
    exact hz
  linarith only [hm,(abs_le.mp hh).2,div_le_div_of_nonneg_right hd hp.le]

/-- A competitor with O(1/t) phase deviations and matching nested
phase score forces sharp reciprocal phase localization. -/
theorem sharp_phase_comparison {m : ℕ} (f : Fin m → ℝ) (θ t M η : ℝ)
    (ht : 0 < t) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (attain : ∃ i, |f i-θ|=η)
    (h : (∑ i,(f i-θ)^2) ≤ M*(η/t+1/t^2)) :
    η*t ≤ M+1 := by
  obtain ⟨i,hi⟩ := attain
  have hsingle : (f i-θ)^2 ≤ ∑ j,(f j-θ)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (f j-θ)) (mem_univ i)
  rw [← sq_abs,hi] at hsingle
  exact reciprocal_phase_bound ht hη hM (hsingle.trans h)

end Coins
