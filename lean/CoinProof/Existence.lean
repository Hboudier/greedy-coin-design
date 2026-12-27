import CoinProof.General

namespace Coins

theorem feasible (j n : Nat) (h : j+1 ≤ n) :
    ∃ cs, Valid cs n ∧ cs.length = j := by
  induction j generalizing n with
  | zero => exact ⟨[],h,rfl⟩
  | succ j ih =>
    obtain ⟨cs,hv,hl⟩ := ih (n-1) (by omega)
    exact ⟨n::cs,⟨by omega,Nat.le_refl _,hv⟩,by simp [hl]⟩

theorem best_attained (n : Nat) (cs : List (List Nat)) (t : Nat) :
    best n cs t = t ∨ ∃ c ∈ cs, best n cs t = cost c n := by
  induction cs generalizing t with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    rw [best]
    rcases ih (min t (cost c n)) with h | ⟨d,hd,he⟩
    · by_cases ht : t ≤ cost c n
      · exact Or.inl (h.trans (Nat.min_eq_left ht))
      · exact Or.inr ⟨c,by simp,h.trans (Nat.min_eq_right (by omega))⟩
    · exact Or.inr ⟨d,by simp [hd],he⟩

/-- The optimum exists for every feasible pair, with a witness computed by solve. -/
theorem exists_optimal (n k : Nat) (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ cs, cs ∈ solve n k ∧ Optimal n k cs := by
  obtain ⟨ds,hv,hl⟩ := feasible (k-1) n (by omega)
  have he := (systems_iff (k-1) n ds).mpr ⟨hv,hl⟩
  suffices ∃ cs, cs ∈ solve n k by
    obtain ⟨cs,h⟩ := this
    exact ⟨cs,h,(solve_iff n k hk cs).mp h⟩
  unfold solve
  cases h : systems (k-1) n with
  | nil => rw [h] at he; contradiction
  | cons c cs =>
    rcases best_attained n cs (cost c n) with e | ⟨d,hd,e⟩
    · exact ⟨c,List.mem_filter.mpr ⟨by simp, by simp [e]⟩⟩
    · exact ⟨d,List.mem_filter.mpr ⟨by simp [hd], by simp [e]⟩⟩

end Coins
