import CoinProof.ReducedOptimizer

noncomputable section
namespace Coins
open Finset Filter

variable {n : ℕ}

def priorityRows (p l : Fin n) (s : ℤ) : Finset (Fin n → ℤ) :=
  let h := s / n
  if s = n*h then
    {fun _ => h, fun i => h+(if i=p then 1 else 0)-(if i=l then 1 else 0)}
  else
    (((univ.erase p).erase l).powerset.filter (fun a => n*h+(a.card:ℤ)+1=s)).image
      fun a i => h+(if i=p then 1 else 0)+(if i ∈ a then 1 else 0)

theorem priorityRows_mem (p l : Fin n) (q : Fin n → ℤ) (pat : PriorityPattern p l q) :
    q ∈ priorityRows p l (∑ i,q i) := by
  have hn : (n:ℤ) ≠ 0 := by have := p.isLt; omega
  unfold priorityRows
  obtain ⟨h,hh⟩ := pat
  rcases hh with ⟨hs,he⟩|⟨a,ha,hb,hc,hs,eq⟩
  · rw [hs,Int.mul_ediv_cancel_left h hn]
    simp only [if_true,mem_insert,mem_singleton]
    exact he.imp funext funext
  · have div : (∑ i,q i)/(n:ℤ) = h := by
      rw [hs,show (n:ℤ)*h+a.card+1=a.card+1+(n:ℤ)*h by ring,
        Int.add_mul_ediv_left _ _ hn, Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
    rw [div]
    dsimp only
    rw [if_neg (by omega)]
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_powerset.mpr ?_,hs.symm⟩,(funext eq).symm⟩
    intro i hi
    simp only [mem_erase,mem_univ,and_true]
    exact ⟨fun e => hb (e ▸ hi),fun e => ha (e ▸ hi)⟩

theorem priorityRows_card (p l : Fin n) (hp : p ≠ l) (hn : 4 ≤ n) (s : ℤ) :
    (priorityRows p l s).card ≤ 2^(n-2) := by
  unfold priorityRows
  dsimp only
  split
  · exact card_le_two.trans (by exact Nat.le_self_pow (by omega) _)
  · refine card_image_le.trans (card_filter_le _ _ |>.trans ?_)
    rw [card_powerset,card_erase_of_mem (by simp [hp.symm]),card_erase_of_mem (mem_univ p),
      card_univ,Fintype.card_fin,Nat.sub_sub]

def priorityStarts (m : ℕ) (t : ℝ) :=
  let z := ((m:ℝ)+2)*t-((m:ℝ)+1)/2
  ({⌊z⌋,⌈z⌉} : Finset ℤ).biUnion (priorityRows (Fin.last (m+1)) 0)

theorem priority_initialization (m : ℕ) (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in atTop, (priorityStarts m t).card ≤ 2^(m+2) ∧
      ∀ {N : ℕ} {cs : List ℕ}, m+2 ≤ N → t^(m+2) = N → Optimal N (m+2) cs →
        ∃ u : Fin (m+2) → ℕ, quotientRow cs N = List.ofFn u ∧
          (fun i => (u i:ℤ)) ∈ priorityStarts m t := by
  obtain ⟨_,_,ev⟩ := eventual_priority_candidates m (by omega)
  obtain ⟨_,_,_,_,red⟩ := reduced_optimizer_theorem m (by omega)
  filter_upwards [ev,red] with t he hr
  let z := ((m:ℝ)+2)*t-((m:ℝ)+1)/2
  let sums : Finset ℤ := {⌊z⌋,⌈z⌉}
  constructor
  · have hp : Fin.last (m+1) ≠ 0 := by simp
    refine (card_biUnion_le_card_mul sums _ (2^m) (fun s _ =>
      priorityRows_card _ _ hp (by omega) s)).trans ?_
    have h : sums.card ≤ 2 := card_le_two
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by decide))
  intro N cs hN root opt
  obtain ⟨u,row,_,_,_,pat⟩ := he hN root opt
  obtain ⟨_,_,v,_,_,_,row',listed,_⟩ := hr hN root opt
  have : v=u := List.ofFn_injective (row'.symm.trans row)
  subst v
  let s := ∑ i,(u i:ℤ)
  have hz : |(s:ℝ)-z| < 1 := by
    rw [abs_sub_comm]
    unfold s z
    push_cast
    exact listed.1.trans_lt (by norm_num)
  have hs : s ∈ sums := by
    simpa only [sums,mem_insert,mem_singleton] using rounding_of_distance hz
  exact ⟨u,row,mem_biUnion.mpr ⟨s,hs,priorityRows_mem _ _ _ (pat hm)⟩⟩

end Coins
