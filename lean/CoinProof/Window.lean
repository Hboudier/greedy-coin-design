import CoinProof.Phase
import CoinProof.Estimates

noncomputable section
namespace Coins

open Finset

/-- If δ is the centered distance of s to an integer and x represents s+z
modulo one, the phase penalty can fall by at most z. -/
theorem phase_shift (δ x z : ℝ) (hz : 0 ≤ z)
    (half : δ^2 ≤ 1/4) (rep : δ^2 ≤ (x-z)^2) :
    δ^2 ≤ x^2 + z := by
  by_cases h : z ≤ x+1/2
  · nlinarith [mul_nonneg hz (sub_nonneg.mpr h), sq_nonneg z]
  · nlinarith [sq_nonneg (x+1/2)]

/-- Fixed-k oscillating main term, with m = k-1. -/
def target (m : ℕ) (t δ : ℝ) : ℝ :=
  (m+1 : ℝ)*t/2 - (5*(m+1 : ℝ)-1)/8 + δ^2/(2*m)

theorem lower_window {m : ℕ} (hm : 2 ≤ m) (t δ z F E : ℝ) (f : Fin m → ℝ)
    (hz : 0 ≤ z) (half : δ^2 ≤ 1/4)
    (rep : δ^2 ≤ ((∑ i, f i) - m/2 - z)^2)
    (approx : ((m+1 : ℝ)*t+z-(m+1 : ℝ))/2 - (∑ i, f i*(1-f i))/2 - E ≤ F) :
    target m t δ + z/4 - E ≤ F := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  let x := (∑ i, f i) - (m : ℝ)/2
  have hs : ∑ i, f i = (m : ℝ) * ((∑ i, f i)/m) := by field_simp
  have hu := phase_bound f _ x hpos hs (le_refl _)
  have he := phase_shift δ x z hz half rep
  have hd : δ^2/(m : ℝ) ≤ x^2/m + z/2 := by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hm')]
  unfold target
  rw [show δ^2/(2*m) = δ^2/(m : ℝ)/2 by ring]
  linarith

/-- Last optimization step. Uniformity is needed for every admissible minimizer. -/
theorem window_conclusion (t D z K U F V : ℝ) (ht : 0 < t)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (hz : 0 ≤ z)
    (quad : D^2 ≤ 8*t*z)
    (lower : V + z/4 - K*(D+1)/t ≤ F)
    (upper : F ≤ V + U/t) :
    let M := 32*K + Real.sqrt (32*(U+K))
    D ≤ M ∧ |F-V| ≤ max U (K*(M+1))/t := by
  let M := 32*K + Real.sqrt (32*(U+K))
  have hc : t*z ≤ 4*(U+K*(D+1)) := by
    have e : z/4 ≤ U/t + K*(D+1)/t := by linarith
    rw [← add_div, le_div_iff₀ ht] at e
    linarith
  have hd : D ≤ M := localization D t z K U hK hU quad hc
  refine ⟨hd, abs_le.mpr ⟨?_,?_⟩⟩
  · have hb : K*(D+1) ≤ max U (K*(M+1)) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith : D+1 ≤ M+1) hK) (le_max_right _ _)
    change -(max U (K*(M+1))/t) ≤ F-V
    linarith [div_le_div_of_nonneg_right hb ht.le]
  · exact le_trans (by linarith : F-V ≤ U/t) (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)

end Coins

