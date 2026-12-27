import CoinProof.Exact

namespace Coins

/-- All systems of j+1 denominations with largest at most n, unit implicit. -/
def systems : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [] else [[]]
  | j+1, n =>
    (List.range (n+1)).flatMap fun a =>
      if 2 ≤ a then (systems j (a-1)).map (a :: ·) else []

theorem systems_iff (j n : Nat) (cs : List Nat) :
    cs ∈ systems j n ↔ Valid cs n ∧ cs.length = j := by
  induction j generalizing cs n with
  | zero =>
    cases cs <;> cases n <;> simp [systems, Valid]
  | succ j ih =>
    rw [systems, List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hm⟩
      rw [List.mem_range] at ha
      split at hm
      · rename_i h
        obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp hm
        have hv := (ih _ _).mp hd
        exact ⟨⟨h,by omega,hv.1⟩,by simp [hv.2]⟩
      · contradiction
    · rintro ⟨hv,hl⟩
      cases cs with
      | nil => simp at hl
      | cons a ds =>
        obtain ⟨ha,han,hds⟩ := hv
        refine ⟨a,List.mem_range.mpr (by omega),?_⟩
        rw [if_pos ha]
        exact List.mem_map.mpr ⟨ds,(ih _ _).mpr ⟨hds,Nat.succ.inj hl⟩,rfl⟩

/-- A single pass finds the least cost, starting from a feasible incumbent. -/
def best (n : Nat) : List (List Nat) → Nat → Nat
  | [], t => t
  | c::cs, t => best n cs (min t (cost c n))

theorem best_iff (n : Nat) (l : List (List Nat)) (t b : Nat) :
    b ≤ best n l t ↔ b ≤ t ∧ ∀ c ∈ l, b ≤ total c n := by
  induction l generalizing t with
  | nil => simp [best]
  | cons c cs ih =>
    rw [best, ih]
    simp [Nat.le_min, cost_eq, and_assoc]

/-- Every tied optimizer is retained. The head supplies a feasible upper bound. -/
def solve (n k : Nat) : List (List Nat) :=
  match systems (k-1) n with
  | [] => []
  | c::cs =>
    let t := best n cs (cost c n)
    (c::cs).filter (fun d => decide (cost d n ≤ t))

def Optimal (n k : Nat) (cs : List Nat) : Prop :=
  Valid cs n ∧ cs.length+1 = k ∧
    ∀ ds, Valid ds n → ds.length+1 = k → total cs n ≤ total ds n

theorem solve_iff (n k : Nat) (hk : 1 ≤ k) (cs : List Nat) :
    cs ∈ solve n k ↔ Optimal n k cs := by
  have mem : ∀ ds, ds ∈ systems (k-1) n ↔ Valid ds n ∧ ds.length+1 = k := by
    intro ds
    rw [systems_iff]
    exact and_congr_right fun _ => by omega
  unfold solve
  cases h : systems (k-1) n with
  | nil =>
    rw [h] at mem
    constructor
    · intro he; contradiction
    · intro ho; exact (mem cs).mpr ⟨ho.1,ho.2.1⟩
  | cons c l =>
    rw [h] at mem
    simp only [List.mem_filter, decide_eq_true_eq, cost_eq, best_iff]
    constructor
    · rintro ⟨hm,hc,hl⟩
      obtain ⟨hv,he⟩ := (mem cs).mp hm
      refine ⟨hv,he,?_⟩
      intro ds hd hdlen
      rcases List.mem_cons.mp ((mem ds).mpr ⟨hd,hdlen⟩) with rfl | hds
      · exact hc
      · exact hl ds hds
    · rintro ⟨hv,he,ho⟩
      have aux : ∀ d ∈ c::l, total cs n ≤ total d n := by
        intro d hd
        exact ho d ((mem d).mp hd).1 ((mem d).mp hd).2
      exact ⟨(mem cs).mpr ⟨hv,he⟩,aux c (by simp),fun d hd => aux d (by simp [hd])⟩

end Coins
