import CoinProof.DepthComparison

noncomputable section
namespace Coins
open Finset

/-- Value of the prescribed quotient digits above an unexpanded tail. -/
def digitPrefix : List ℕ → List ℕ → ℕ
  | a::cs,q::qs => a*q+digitPrefix cs qs
  | _,_ => 0

def DigitFeasible : List ℕ → List ℕ → ℕ → Prop
  | [], [], _ => True
  | a::cs,q::qs,w =>
    0<a ∧ digitPrefix cs qs+w<a ∧ DigitFeasible cs qs w
  | _,_,_ => False

theorem digit_prefix_divmod {cs qs : List ℕ} {a q w : ℕ}
    (h : DigitFeasible (a::cs) (q::qs) w) :
    (digitPrefix (a::cs) (q::qs)+w)/a=q ∧
    (digitPrefix (a::cs) (q::qs)+w)%a=digitPrefix cs qs+w := by
  have ha := h.1
  have hr := h.2.1
  rw [digitPrefix,add_assoc,add_comm (a*q),Nat.add_mul_div_left _ _ ha,
    Nat.div_eq_of_lt hr,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

/-- Exact affine contribution of any number of fixed quotient digits.
The lower system is fixed and its tail cost is retained exactly. -/
def prefixSlope : List ℕ → List ℕ → ℕ
  | _::cs,q::qs => q+prefixSlope cs qs
  | _,_ => 0

def prefixConst : List ℕ → List ℕ → List ℕ → ℕ
  | a::cs,q::qs,tail =>
    a*tri q+q*digitPrefix cs qs+q*total (cs++tail) a+prefixConst cs qs tail
  | _,_,_ => 0

theorem fixed_digit_cost {cs qs tail : List ℕ} {w : ℕ}
    (h : DigitFeasible cs qs w) :
    total (cs++tail) (digitPrefix cs qs+w) =
      prefixSlope cs qs*w+prefixConst cs qs tail+total tail w := by
  induction cs generalizing qs w with
  | nil =>
    cases qs with
    | nil => simp [digitPrefix,prefixSlope,prefixConst]
    | cons q qs => contradiction
  | cons a cs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨hq,hr⟩ := digit_prefix_divmod h
      rw [List.cons_append,blocks (cs++tail) a _ h.1,hq,hr,ih h.2.2]
      simp only [prefixSlope,prefixConst]
      ring

/-- All constraints from fixed quotient digits are affine inequalities
in the remaining integer tail. Their intersection is an interval. -/
theorem digit_feasible_between {cs qs : List ℕ} {x y w : ℕ}
    (hx : DigitFeasible cs qs x) (hy : DigitFeasible cs qs y)
    (hl : x≤w) (hu : w≤y) : DigitFeasible cs qs w := by
  induction cs generalizing qs x y w with
  | nil => cases qs <;> assumption
  | cons a cs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs => exact ⟨hx.1,by have := hy.2.1; omega,ih hx.2.2 hy.2.2 hl hu⟩

theorem tail_polynomial_expansion (a q H B u v w : ℤ) :
    tailTwice a q H B u v w =
      ((a-q)*(a-q-1)+2*q)*w^2 +
      (tailTwice a q H B u v 1-tailTwice a q H B u v 0-
        ((a-q)*(a-q-1)+2*q))*w+tailTwice a q H B u v 0 := by
  unfold tailTwice cellBlockTwice
  ring

theorem tail_cell_recovery (a q H B u v l r p x : ℤ)
    (hq : 0<q) (hl : l≤x) (hr : x≤r)
    (h₁ : 2*((a-q)*(a-q-1)+2*q)*p ≤
      -(tailTwice a q H B u v 1-tailTwice a q H B u v 0-
        ((a-q)*(a-q-1)+2*q)))
    (h₂ : -(tailTwice a q H B u v 1-tailTwice a q H B u v 0-
        ((a-q)*(a-q-1)+2*q)) ≤ 2*((a-q)*(a-q-1)+2*q)*(p+1))
    (mini : ∀ y, l≤y → y≤r → tailTwice a q H B u v x ≤ tailTwice a q H B u v y) :
    x=max l (min r p) ∨ x=max l (min r (p+1)) := by
  apply clipped_vertex _ _ _ l r p x (three_cell_curvature_pos a q hq) hl hr h₁ h₂
  intro y hy hy'
  have hh := mini y hy hy'
  rw [tail_polynomial_expansion a q H B u v x,tail_polynomial_expansion a q H B u v y] at hh
  exact hh

/-- The abstract induction used in the bounded search. An actual optimum
is retained at every depth if its initial row survives and every valid
next-row step retains it. -/
def followRows {α : Type*} [DecidableEq α] (children : ℕ → α → Finset α) : ℕ → Finset α → Finset α
  | 0, roots => roots
  | d+1, roots => (followRows children d roots).biUnion (children d)

theorem retained_at_depth {α : Type*} [DecidableEq α] (children : ℕ → α → Finset α)
    (root : Finset α) (path : ℕ → α) (depth : ℕ)
    (hroot : path 0∈root) (step : ∀ d<depth,path (d+1)∈children d (path d)) :
    path depth∈followRows children depth root := by
  induction depth with
  | zero => exact hroot
  | succ d ih =>
    rw [followRows]
    exact mem_biUnion.mpr ⟨path d,ih (fun i hi => step i (by omega)),step d (by omega)⟩

/-- Exact minimization over a finite retained set recovers all ties once
every genuine optimizer has been retained and all candidates are valid. -/
theorem retained_exact_ties {N k : ℕ} (s : Finset (List ℕ))
    (valid : ∀ cs∈s, Valid cs N ∧ cs.length+1=k)
    (retain : ∀ cs, Optimal N k cs → cs∈s)
    (exist : ∃ cs, Optimal N k cs) (a : List ℕ) :
    Optimal N k a ↔ a∈s ∧ ∀ b∈s, total a N≤total b N := by
  constructor
  · intro h
    exact ⟨retain a h,fun b hb => h.2.2 b (valid b hb).1 (valid b hb).2⟩
  · rintro ⟨ha,hmin⟩
    obtain ⟨cs,hcs⟩ := exist
    refine ⟨(valid a ha).1,(valid a ha).2,?_⟩
    intro b hb hlen
    exact (hmin cs (retain cs hcs)).trans (hcs.2.2 b hb hlen)

/-- For one tested sum, the rounding rule allows at most two values
at each position. Any feasibility restriction can only reduce the count. -/
theorem binary_row_card {n : ℕ} (rows : Finset (Fin n → ℕ))
    (lower upper : Fin n → ℕ)
    (allowed : ∀ a ∈ rows, ∀ i, a i = lower i ∨ a i = upper i) :
    rows.card ≤ 2^n := by
  classical
  let encode (a : Fin n → ℕ) (i : Fin n) : Bool :=
    if a i = lower i then false else true
  have count : rows.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := by
    refine card_le_card_of_injOn encode (fun _ _ => mem_univ _) ?_
    intro a ha b hb eq
    funext i
    have same := congrFun eq i
    change (if a i = lower i then false else true) =
      (if b i = lower i then false else true) at same
    by_cases h₁ : a i = lower i <;> by_cases h₂ : b i = lower i
    · exact h₁.trans h₂.symm
    · simp [h₁, h₂] at same
    · simp [h₁, h₂] at same
    · exact ((allowed a ha i).resolve_left h₁).trans
        ((allowed b hb i).resolve_left h₂).symm
  simpa [Fintype.card_fun] using count

/-- Trying up to two digit sums doubles the bound for a single rounded row. -/
theorem rounded_rows_card {n : ℕ} (sums : Finset ℤ) (rows : ℤ → Finset (Fin n → ℕ))
    (lower upper : ℤ → Fin n → ℕ) (hs : sums.card ≤ 2)
    (allowed : ∀ L ∈ sums, ∀ a ∈ rows L, ∀ i, a i = lower L i ∨ a i = upper L i) :
    (sums.biUnion rows).card ≤ 2^(n+1) := by
  rw [pow_succ]
  calc
    (sums.biUnion rows).card ≤ sums.card * 2^n :=
      card_biUnion_le_card_mul _ _ _ (fun L hL =>
        binary_row_card (rows L) (lower L) (upper L) (allowed L hL))
    _ ≤ 2 * 2^n := Nat.mul_le_mul_right _ hs
    _ = _ := Nat.mul_comm _ _

/-- Each layer multiplies the number of retained arrays by at most its
branching bound. Identical arrays reached from different parents count once. -/
theorem follow_rows_card {α : Type*} [DecidableEq α]
    (children : ℕ → α → Finset α) (bound : ℕ → ℕ) (roots : Finset α) (depth : ℕ)
    (step : ∀ d < depth, ∀ a ∈ followRows children d roots, (children d a).card ≤ bound d) :
    (followRows children depth roots).card ≤ roots.card * ∏ d ∈ range depth, bound d := by
  induction depth with
  | zero => simp [followRows]
  | succ d ih =>
    rw [followRows, prod_range_succ, ← mul_assoc]
    exact (card_biUnion_le_card_mul _ _ _ (step d (Nat.lt_succ_self d))).trans
      (Nat.mul_le_mul_right _ (ih (fun i hi => step i (Nat.lt.step hi))))

/-- The branching bound in the manuscript. The hypotheses describe the
initial, row and terminal
branching bounds, independently of optimizer retention. -/
theorem bounded_final_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (k : ℕ) (children : ℕ → α → Finset α) (roots : Finset α) (terminal : α → Finset β)
    (initial : roots.card ≤ 2^k)
    (step : ∀ d < k-3, ∀ a ∈ followRows children d roots,
      (children d a).card ≤ 2^(k-d))
    (last : ∀ a ∈ followRows children (k-3) roots, (terminal a).card ≤ 6) :
    ((followRows children (k-3) roots).biUnion terminal).card ≤
      6 * 2^k * ∏ n ∈ Ico 3 k, (2:ℕ)^(n+1) := by
  rw [prod_Ico_eq_prod_range, ← prod_range_reflect (fun j => (2:ℕ)^(3+j+1)) (k-3)]
  have reindex : (∏ d ∈ range (k-3), (2:ℕ)^(3+(k-3-1-d)+1)) =
      ∏ d ∈ range (k-3), (2:ℕ)^(k-d) := by
    refine prod_congr rfl ?_
    intro d hd
    have := mem_range.mp hd
    congr 1
    omega
  rw [reindex]
  let product := ∏ d ∈ range (k-3), (2:ℕ)^(k-d)
  have hc := follow_rows_card children (fun d => 2^(k-d)) roots (k-3) step
  calc
    _ ≤ (followRows children (k-3) roots).card * 6 :=
      card_biUnion_le_card_mul _ _ _ last
    _ ≤ (roots.card * product) * 6 := Nat.mul_le_mul_right _ hc
    _ ≤ (2^k * product) * 6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ initial)
    _ = _ := by dsimp [product]; ac_rfl

/-- For fixed terminal quotient and feasibility interval, both clipped
neighbors of the rational vertex are computed with integer division. -/
def tailCellCandidates (a q H B u v l r : ℤ) : Finset ℤ :=
  let curvature := (a-q)*(a-q-1)+2*q
  let linear := tailTwice a q H B u v 1 - tailTwice a q H B u v 0 - curvature
  let p := (-linear)/(2*curvature)
  {max l (min r p), max l (min r (p+1))}

theorem tail_cell_candidates_card (a q H B u v l r : ℤ) :
    (tailCellCandidates a q H B u v l r).card ≤ 2 := by
  unfold tailCellCandidates
  exact card_le_two

theorem tail_cell_candidates_complete (a q H B u v l r x : ℤ)
    (hq : 0 < q) (hl : l ≤ x) (hr : x ≤ r)
    (mini : ∀ y, l ≤ y → y ≤ r → tailTwice a q H B u v x ≤ tailTwice a q H B u v y) :
    x ∈ tailCellCandidates a q H B u v l r := by
  let curvature := (a-q)*(a-q-1)+2*q
  let linear := tailTwice a q H B u v 1 - tailTwice a q H B u v 0 - curvature
  let p := (-linear)/(2*curvature)
  have hc : 0 < curvature := three_cell_curvature_pos a q hq
  have hp : 0 < 2*curvature := by omega
  have eq : (-linear) % (2*curvature) + 2*curvature*p = -linear :=
    Int.emod_add_mul_ediv (-linear) (2*curvature)
  have lo : 2*curvature*p ≤ -linear := by
    linarith only [eq, Int.emod_nonneg (-linear) hp.ne']
  have hi : -linear ≤ 2*curvature*(p+1) := by
    linarith only [eq, Int.emod_lt_of_pos (-linear) hp]
  have hx := tail_cell_recovery a q H B u v l r p x hq hl hr lo hi mini
  simpa only [tailCellCandidates, Finset.mem_insert, Finset.mem_singleton] using hx

/-- All terminal candidates for the three possible values of the last
quotient. The interval endpoints and affine coefficients can depend on
that quotient. -/
def terminalCandidates (a q B : ℤ) (u v l r : ℤ → ℤ) : Finset ℤ :=
  ({B/a, B/a+1, B/a+2} : Finset ℤ).biUnion fun H =>
    tailCellCandidates a q H B (u H) (v H) (l H) (r H)

theorem terminal_candidates_card (a q B : ℤ) (u v l r : ℤ → ℤ) :
    (terminalCandidates a q B u v l r).card ≤ 6 := by
  let cells : Finset ℤ := {B/a, B/a+1, B/a+2}
  have hc : cells.card ≤ 3 := by
    unfold cells
    exact card_le_three
  exact (card_biUnion_le_card_mul cells _ 2 (fun H _ =>
    tail_cell_candidates_card a q H B (u H) (v H) (l H) (r H))).trans
      (Nat.mul_le_mul_right 2 hc)

theorem terminal_candidates_complete (a q B w : ℤ) (u v l r : ℤ → ℤ)
    (ha : 0 < a) (hq : 0 < q) (hw₀ : 0 ≤ w) (hwa : w < a)
    (hd₀ : 0 ≤ a-q) (hd₂ : a-q ≤ 2)
    (H : ℤ) (hH : H = (B+(a-q)*w)/a)
    (hl : l H ≤ w) (hr : w ≤ r H)
    (mini : ∀ y, l H ≤ y → y ≤ r H →
      tailTwice a q H B (u H) (v H) w ≤ tailTwice a q H B (u H) (v H) y) :
    w ∈ terminalCandidates a q B u v l r := by
  have bounds := tail_quotients a (a-q) w B ha hw₀ hwa hd₀ hd₂
  rw [← hH] at bounds
  have member : H = B/a ∨ H = B/a+1 ∨ H = B/a+2 := by omega
  exact mem_biUnion.mpr ⟨H, by simpa only [mem_insert, mem_singleton] using member,
    tail_cell_candidates_complete a q H B (u H) (v H) (l H) (r H) w hq hl hr mini⟩

end Coins
