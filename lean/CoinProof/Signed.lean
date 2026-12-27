import CoinProof.Identities
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Coins

def mean (cs : List ℕ) (n : ℕ) : ℝ := (total cs n : ℝ) / n

/-- The incomplete block correction. No division by the remainder. -/
def correction (cs : List ℕ) (a n : ℕ) : ℝ :=
  let r : ℝ := ↑(n % a)
  (r * (a-r) / (2*a) + total cs (n%a) - r * mean cs a) / n

theorem tri_real (a : ℕ) : 2 * (tri a : ℝ) = (a : ℝ)^2 - a := by
  exact_mod_cast tri_int a

theorem signed_step (cs : List ℕ) (a n : ℕ) (ha : 0 < a) (hn : 0 < n) :
    mean (a::cs) n = mean cs a + ((n : ℝ)/a-1)/2 + correction cs a n := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold correction mean
  rw [blocks cs a n ha]
  dsimp only
  push_cast
  field_simp
  generalize hq : n / a = Q at *
  generalize hr : n % a = R at *
  have e : (n : ℝ) = (a : ℝ)*Q + R := by exact_mod_cast (by rw [← hq, ← hr]; exact (Nat.div_add_mod n a).symm : n = a*Q+R)
  rw [e]
  linarith only [congrArg (fun z : ℝ => (a : ℝ)^2*z) (tri_real Q)]

def ratioSum : List ℕ → ℕ → ℝ
  | [], n => n
  | a::cs, n => (n : ℝ)/a + ratioSum cs a

def errorSum : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => correction cs a n + errorSum cs a

/-- Telescoping cost identity for any number of denominations. -/
theorem signed_total (cs : List ℕ) (n : ℕ) (v : Valid cs n) :
    mean cs n = (ratioSum cs n - (cs.length+1 : ℝ))/2 + errorSum cs n := by
  induction cs generalizing n with
  | nil =>
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt v)
    simp only [mean, unit_total, ratioSum, List.length_nil, Nat.cast_zero, errorSum]
    field_simp
    linarith [tri_real n]
  | cons a cs ih =>
    obtain ⟨ha, han, hv⟩ := v
    have v' : Valid cs a := by
      cases cs <;> simp only [Valid] at hv ⊢
      · omega
      · exact ⟨hv.1,by have := hv.2.1; omega,hv.2.2⟩
    rw [signed_step cs a n (by omega) (by omega), ih a v', ratioSum, errorSum,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end Coins

