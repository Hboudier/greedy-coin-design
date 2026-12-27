import CoinProof.Bounds

namespace Coins

def splitBox : Box → Nat → Box × Box
  | [], _ => ([],[])
  | (l,u)::bs, 0 =>
    let m := (l+u)/2
    ((l,m)::bs,(min (m+1) u,u)::bs)
  | p::bs, i+1 =>
    let t := splitBox bs i
    (p::t.1,p::t.2)

theorem covered {bs : Box} {cs : List Nat} (h : Inside bs cs) (i : Nat) :
    Inside (splitBox bs i).1 cs ∨ Inside (splitBox bs i).2 cs := by
  induction bs generalizing cs i with
  | nil => exact Or.inl h
  | cons p bs ih =>
    obtain ⟨l,u⟩ := p
    cases cs with
    | nil => contradiction
    | cons a cs =>
      obtain ⟨hl,hu,ht⟩ := h
      cases i with
      | zero =>
        simp only [splitBox, Inside]
        by_cases hm : a ≤ (l+u)/2
        · exact Or.inl ⟨hl,hm,ht⟩
        · exact Or.inr ⟨by omega,hu,ht⟩
      | succ i =>
        rcases ih ht i with h' | h'
        · exact Or.inl ⟨hl,hu,h'⟩
        · exact Or.inr ⟨hl,hu,h'⟩

def fixed : Box → Bool
  | [] => true
  | (l,u)::bs => l == u && fixed bs

theorem fixed_eq {bs : Box} {cs : List Nat} (h : Inside bs cs)
    (f : fixed bs = true) : cs = bs.map Prod.fst := by
  induction bs generalizing cs with
  | nil => cases cs <;> first | rfl | contradiction
  | cons p bs ih =>
    obtain ⟨l,u⟩ := p
    cases cs with
    | nil => contradiction
    | cons a cs =>
      obtain ⟨hl,hu,ht⟩ := h
      simp only [fixed, Bool.and_eq_true, beq_iff_eq] at f
      have := f.1
      simp [ih ht f.2, show a = l by omega]

def check (n t : Nat) (wins : List (List Nat)) : Nat → Box → Bool
  | 0, bs => !possible bs n || decide (t < bound bs n) ||
      (fixed bs && wins.contains (bs.map Prod.fst))
  | d+1, bs =>
    if !possible bs n || decide (t < bound bs n) then true
    else if fixed bs then wins.contains (bs.map Prod.fst)
    else
      let p := splitBox bs (d % bs.length)
      check n t wins d p.1 && check n t wins d p.2

theorem sound {n t : Nat} {wins : List (List Nat)} {d : Nat} {bs : Box}
    {cs : List Nat} (ok : check n t wins d bs = true)
    (h : Inside bs cs) (v : Valid cs n) (low : total cs n ≤ t) : cs ∈ wins := by
  induction d generalizing bs with
  | zero =>
    have hb := Nat.not_lt_of_ge (Nat.le_trans (bound_le h n) low)
    simp [check, possible_of_valid h v, hb] at ok
    rw [fixed_eq h ok.1]
    exact ok.2
  | succ d ih =>
    have hb := Nat.not_lt_of_ge (Nat.le_trans (bound_le h n) low)
    rw [check] at ok
    simp only [possible_of_valid h v, hb, decide_false, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, if_false] at ok
    split at ok
    · rename_i hf
      rw [fixed_eq h hf]
      simpa using ok
    · simp only [Bool.and_eq_true] at ok
      rcases covered h (d % bs.length) with h' | h'
      · exact ih ok.1 h'
      · exact ih ok.2 h'

end Coins

