import CoinProof.Blocks

namespace Coins

theorem tri_eq (n : Nat) : tri n = n * (n-1) / 2 := by
  have h := twice_tri n
  omega

def cost : List Nat → Nat → Nat
  | [], n => n * (n-1) / 2
  | a :: cs, n =>
    let q := n / a
    let r := n % a
    a * (q * (q-1) / 2) + q*r + q * cost cs a + cost cs r

theorem cost_eq (cs : List Nat) (N : Nat) : cost cs N = total cs N := by
  induction cs generalizing N with
  | nil => rw [cost, unit_total, tri_eq]
  | cons a cs ih =>
    cases a with
    | zero =>
      have h : ∀ n, total (0::cs) n = total cs n := by
        intro n
        induction n with
        | zero => rfl
        | succ n hn => simp [total, hn, greedy]
      simp [cost, h, ih]
    | succ a =>
      rw [blocks cs _ _ (by omega), tri_eq]
      simp only [cost, ih]

theorem endpoint (cs : List Nat) (n : Nat) :
    total cs (n+1) - total cs n = greedy cs n := by
  rw [total, Nat.add_sub_cancel_left]

end Coins

