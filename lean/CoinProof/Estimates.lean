import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Coins

/-- The factor 32 comes from the quadratic bound 8 and the phase slope 1/4. -/
theorem localization (D t z K U : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (quad : D^2 ≤ 8*t*z) (compare : t*z ≤ 4*(U+K*(D+1))) :
    D ≤ 32*K + Real.sqrt (32*(U+K)) := by
  have h := Real.sq_sqrt (show 0 ≤ 32*(U+K) by linarith)
  have hn := Real.sqrt_nonneg (32*(U+K))
  by_contra! hbig
  have hp := mul_pos (show 0 < D-32*K-Real.sqrt (32*(U+K)) by linarith)
    (show 0 < D-32*K+Real.sqrt (32*(U+K)) by linarith)
  have hk := mul_nonneg hK (show 0 ≤ D-32*K by linarith)
  linarith

/-- Replacing the two-coin coefficient without expanding its phase. -/
theorem two_remainder (t δ p : ℝ) (ht : 0 < t) (hd : |δ| ≤ 2)
    (hp : 0 ≤ p) (hu : p ≤ 1/4) :
    |(δ^2-δ)*p/(2*t^2)| ≤ 3/(4*t^2) := by
  have h := abs_le.mp hd
  have h₁ : δ^2-δ ≤ 6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 2+δ by linarith)]
  have h₂ : -6 ≤ δ^2-δ := by nlinarith [sq_nonneg δ]
  have h₃ := mul_le_mul_of_nonneg_right h₁ hp
  have h₄ := mul_le_mul_of_nonneg_right h₂ hp
  rw [abs_div, abs_of_pos (show 0 < 2*t^2 by positivity)]
  have h₅ : |(δ^2-δ)*p| ≤ 3/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ (3/2)/(2*t^2) := div_le_div_of_nonneg_right h₅ (by positivity)
    _ = _ := by ring

end Coins
