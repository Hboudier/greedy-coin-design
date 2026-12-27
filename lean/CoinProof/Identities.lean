import CoinProof.Exact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Coins

theorem tri_int (n : ℕ) : 2 * (tri n : ℤ) = (n : ℤ)^2 - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri]
    push_cast
    linarith

/-- Two-denomination prefix identity with denominators cleared, including L = 0. -/
theorem two_prefix (a L : ℕ) (ha : 0 < a) :
    2 * (a : ℤ) * total [a] L =
    (L : ℤ)^2 + (a : ℤ) * (a - 2 : ℤ) * L -
      (a - 1 : ℤ) * (L % a : ℕ) * ((a : ℤ) - (L % a : ℕ)) := by
  rw [blocks [] a L ha, unit_total, unit_total]
  let q := L / a
  let r := L % a
  have hL : (L : ℤ) = (a : ℤ)*q + r := by
    exact_mod_cast (Nat.div_add_mod L a).symm
  change 2 * (a : ℤ) * ((↑(a * tri q + q*r + q * tri a + tri r)) : ℤ) =
    (L : ℤ)^2 + (a : ℤ) * (a - 2 : ℤ) * L - (a - 1 : ℤ) * r * ((a : ℤ) - r)
  push_cast
  rw [hL]
  linarith only [congrArg (fun z : ℤ => (a : ℤ)^2*z) (tri_int q),
    congrArg (fun z : ℤ => (a : ℤ)*q*z) (tri_int a),
    congrArg (fun z : ℤ => (a : ℤ)*z) (tri_int r)]

end Coins
