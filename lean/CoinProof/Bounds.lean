import CoinProof.Exact

namespace Coins

abbrev Box := List (Nat × Nat)

def Inside : Box → List Nat → Prop
  | [], [] => True
  | (l,u)::bs, a::cs => l ≤ a ∧ a ≤ u ∧ Inside bs cs
  | _, _ => False

theorem monotone_total (cs : List Nat) {m n : Nat} (h : m ≤ n) :
    total cs m ≤ total cs n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Count only complete blocks shared across the interval and a common prefix. -/
def bound : Box → Nat → Nat
  | [], n => n * (n-1) / 2
  | (l,u)::bs, n =>
    let q := n / u
    let r := min l (n % u)
    l * (q*(q-1)/2) + q*r + q * bound bs l + bound bs r

theorem bound_le {bs : Box} {cs : List Nat} (h : Inside bs cs) (n : Nat) :
    bound bs n ≤ total cs n := by
  induction bs generalizing cs n with
  | nil =>
    cases cs with
    | nil => rw [bound, unit_total, tri_eq]; exact Nat.le_refl _
    | cons => contradiction
  | cons p bs ih =>
    obtain ⟨l,u⟩ := p
    cases cs with
    | nil => contradiction
    | cons a cs =>
      obtain ⟨hla,hau,ht⟩ := h
      let q := n / u
      let r := min l (n%u)
      have hr : r ≤ a := Nat.le_trans (Nat.min_le_left _ _) hla
      have hn : a*q+r ≤ n := by
        exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right q hau)
          (Nat.min_le_right l (n%u))) (Nat.le_of_eq (Nat.div_add_mod n u))
      apply Nat.le_trans _ (monotone_total (a::cs) hn)
      rw [partial_block cs a q r hr, whole_blocks, tri_eq, bound]
      have h₁ := Nat.mul_le_mul_right (q*(q-1)/2) hla
      have h₂ := Nat.mul_le_mul_left q (Nat.le_trans (ih ht l) (monotone_total cs hla))
      have h₃ := ih ht r
      change l*(q*(q-1)/2) + q*r + q*bound bs l + bound bs r ≤ _
      omega

def possible : Box → Nat → Bool
  | [], _ => true
  | (l,u)::bs, n => decide (l ≤ n) && possible bs (u-1)

theorem possible_of_valid {bs : Box} {cs : List Nat} {n : Nat}
    (h : Inside bs cs) (v : Valid cs n) : possible bs n = true := by
  induction bs generalizing cs n with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨l,u⟩ := p
    cases cs with
    | nil => contradiction
    | cons a cs =>
      obtain ⟨hl,hu,ht⟩ := h
      obtain ⟨_,ha,hv⟩ := v
      have v' : Valid cs (u-1) := by
        cases cs <;> simp only [Valid] at hv ⊢
        · omega
        · exact ⟨hv.1, by have := hv.2.1; omega, hv.2.2⟩
      simp [possible, Nat.le_trans hl ha, ih ht v']

end Coins

