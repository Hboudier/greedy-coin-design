import Std

namespace Coins

/-- Extra denominations are in descending order. The unit coin is implicit. -/
def Valid : List Nat → Nat → Prop
  | [], N => 1 ≤ N
  | a :: cs, N => 2 ≤ a ∧ a ≤ N ∧ Valid cs (a-1)

def greedy : List Nat → Nat → Nat
  | [], n => n
  | a :: cs, n => n / a + greedy cs (n % a)

def total (cs : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total cs n + greedy cs n

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

theorem twice_tri (n : Nat) : 2 * tri n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, ih, Nat.succ_sub_one, Nat.succ_mul n n]
    have h := Nat.mul_sub_left_distrib n n 1
    rw [Nat.mul_one] at h
    have hn : n ≤ n*n := Nat.le_mul_self n
    omega

theorem unit_total (N : Nat) : total [] N = tri N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [total, ih, greedy, tri]

theorem partial_block (cs : List Nat) (a q r : Nat) (hr : r ≤ a) :
    total (a::cs) (a*q+r) = total (a::cs) (a*q) + q*r + total cs r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [← Nat.add_assoc, total, ih (by omega), greedy, Nat.add_comm (a*q) r,
        Nat.add_mul_div_left _ _ (by omega : 0 < a), Nat.div_eq_of_lt hr,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, total, Nat.mul_succ]
    omega

theorem whole_blocks (cs : List Nat) (a q : Nat) :
    total (a::cs) (a*q) = a*tri q + q*total cs a := by
  induction q with
  | zero => simp [total, tri]
  | succ q ih =>
    rw [Nat.mul_succ, partial_block cs a q a (Nat.le_refl _), ih, tri,
        Nat.mul_add, Nat.succ_mul, Nat.mul_comm q a]
    omega

theorem blocks (cs : List Nat) (a N : Nat) (ha : 0 < a) :
    total (a::cs) N = a*tri (N/a) + (N/a)*(N%a) +
      (N/a)*total cs a + total cs (N%a) := by
  have h := partial_block cs a (N/a) (N%a) (Nat.le_of_lt (Nat.mod_lt N ha))
  rw [Nat.div_add_mod, whole_blocks] at h
  omega

end Coins

