import CoinProof.Search

namespace Coins

theorem initial {cs : List Nat} {n N : Nat} (h : Valid cs n) (hn : n ≤ N) :
    Inside (List.replicate cs.length (2,N)) cs := by
  induction cs generalizing n with
  | nil => trivial
  | cons a cs ih =>
    obtain ⟨hl,ha,hv⟩ := h
    rw [List.length_cons, List.replicate_succ]
    exact ⟨hl, by omega, ih hv (by omega)⟩

/-- All named candidates are feasible, cost exactly t, and exhaust the sublevel set. -/
structure Certified (n k t : Nat) (wins : List (List Nat)) : Prop where
  exists_winner : wins ≠ []
  attained : ∀ cs ∈ wins, Valid cs n ∧ cs.length + 1 = k ∧ total cs n = t
  exhaustive : ∀ cs, Valid cs n → cs.length + 1 = k → total cs n ≤ t → cs ∈ wins

theorem Certified.optimal {n k t : Nat} {wins : List (List Nat)}
    (cert : Certified n k t wins) (cs : List Nat) (v : Valid cs n)
    (len : cs.length + 1 = k) :
    t ≤ total cs n ∧ (total cs n = t ↔ cs ∈ wins) := by
  have h := cert.exhaustive cs v len
  have he : cs ∈ wins → total cs n = t := fun m => (cert.attained cs m).2.2
  exact ⟨by by_cases hl : total cs n ≤ t
            · have := he (h hl); omega
            · omega, fun e => h (Nat.le_of_eq e), he⟩

theorem certify {n j t d : Nat} {wins : List (List Nat)}
    (ok : check n t wins d (List.replicate j (2,n)) = true)
    (hne : wins ≠ [])
    (hit : ∀ cs ∈ wins, Valid cs n ∧ cs.length + 1 = j+1 ∧ cost cs n = t) :
    Certified n (j+1) t wins := by
  refine ⟨hne, ?_, ?_⟩
  · simpa only [cost_eq] using hit
  · intro cs v len low
    have h := initial v (Nat.le_refl n)
    rw [Nat.succ.inj len] at h
    exact sound ok h v low

theorem joinChecks (n t : Nat) (wins : List (List Nat)) (d : Nat) (bs : Box)
    (hf : fixed bs = false)
    (left : check n t wins d (splitBox bs (d % bs.length)).1 = true)
    (right : check n t wins d (splitBox bs (d % bs.length)).2 = true) :
    check n t wins (d+1) bs = true := by
  rw [check]
  simp [hf, left, right]

end Coins

