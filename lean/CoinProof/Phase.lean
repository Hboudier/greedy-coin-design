import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Coins

open Finset

/-- The nonnegative slack in the phase bound is exactly the variance. -/
theorem phase_identity {m : ℕ} (f : Fin m → ℝ) (θ : ℝ)
    (hs : ∑ i, f i = m * θ) :
    ∑ i, f i * (1 - f i) =
      (m : ℝ) * θ * (1 - θ) - ∑ i, (f i - θ)^2 := by
  have e : ∀ i, f i * (1 - f i) + (f i - θ)^2 = (1-2*θ)*f i + θ^2 := by
    intro i
    ring
  have h := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem phase_bound {m : ℕ} (f : Fin m → ℝ) (θ δ : ℝ)
    (hm : 0 < (m : ℝ)) (hs : ∑ i, f i = m * θ)
    (hd : δ^2 ≤ ((∑ i, f i) - m/2)^2) :
    ∑ i, f i * (1 - f i) ≤ (m : ℝ)/4 - δ^2/m := by
  rw [phase_identity f θ hs]
  rw [hs] at hd
  have h : 0 ≤ ∑ i, (f i - θ)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (m : ℝ) * θ * (1-θ) = m/4 - (m*θ-m/2)^2/m := by
    field_simp
    ring
  rw [he]
  linarith [div_le_div_of_nonneg_right hd hm.le]

/-- Exact error before estimating the three-coin quadratic correction. -/
theorem three_penalty (t x y z : ℝ) (ht : t ≠ 0)
    (hp : (t+x)*(t+y)*(t+z) = t^3) :
    (x+y+z)/2 = (x^2+y^2+z^2)/(4*t) - (x+y+z)^2/(4*t) - x*y*z/(2*t^2) := by
  field_simp
  linarith

end Coins

