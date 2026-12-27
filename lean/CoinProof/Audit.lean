import CoinProof.Refined
import CoinProof.Expansion
import CoinProof.Cells
import CoinProof.Endpoints
import CoinProof.SignedRemainder

noncomputable section
namespace Coins
open Finset

/-- The block relaxation used in the descending verifier is a lower bound
even when the available denominations exceed the length under evaluation. -/
theorem relaxed_blocks (B : ℕ → ℕ → ℕ)
    (base : ∀ L, B 0 L ≤ tri L)
    (skip : ∀ j L, B (j+1) L ≤ B j L)
    (step : ∀ j L a, 2 ≤ a → a < L →
      B (j+1) L ≤ a*tri (L/a)+(L/a)*(L%a)+(L/a)*B j a+B j (L%a))
    {cs : List ℕ} {M : ℕ} (v : Valid cs M) (L : ℕ) :
    B cs.length L ≤ total cs L := by
  induction cs generalizing M L with
  | nil => rw [unit_total]; exact base L
  | cons a cs ih =>
    obtain ⟨ha, _, hv⟩ := v
    rw [List.length_cons, blocks cs a L (by omega)]
    by_cases h : a < L
    · exact (step _ L a ha h).trans (Nat.add_le_add
        (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (ih hv a))) (ih hv (L%a)))
    by_cases e : L = a
    · subst L
      have ap : 0 < a := by omega
      simpa [Nat.div_self ap, tri, total] using (skip cs.length a).trans (ih hv a)
    · have lt : L < a := by omega
      simpa [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, tri] using
        (skip cs.length L).trans (ih hv L)

/-- Unroll a column without referring to the cost at the current level.
Each entry uses corrections only from strictly smaller prefixes. -/
def column : List ℕ → ℕ → ℕ → ℝ
  | [], a, L => -(a:ℝ)*((a:ℝ)-1)*P (frac a L)/2
  | d::cs, a, L =>
    -(a:ℝ)*(((a:ℝ)/d-1)*P (frac a L)/2+frac a L*correction cs d a)
      + column cs d (L%a)

theorem column_eq {cs : List ℕ} {a : ℕ} (v : Valid cs a) (L : ℕ) :
    column cs a L = J cs a L := by
  induction cs generalizing a L with
  | nil =>
    have ha := vp v
    rw [column]
    unfold J mean P frac
    dsimp only
    rw [unit_total, unit_total]
    have tr : ∀ n : ℕ, (tri n : ℝ) = ((n:ℝ)^2-n)/2 := fun n => by linarith [tri_real n]
    rw [tr, tr]
    field_simp
    ring
  | cons d cs ih =>
    have ha := vp v
    have hv := valid_up v.2.2 (Nat.sub_le d 1)
    have hd := vp hv
    have dp : 0 < d := by exact_mod_cast hd
    have ap : 0 < a := by exact_mod_cast ha
    rw [column, ih hv]
    conv_rhs => unfold J
    dsimp only
    rw [nested_prefix cs d _ dp, signed_step cs d a dp ap]
    unfold P frac
    field_simp
    ring

theorem column_correction {cs : List ℕ} {a : ℕ} (v : Valid cs a) (L : ℕ) :
    column cs a L / L = correction cs a L := by
  rw [column_eq v]
  rfl

/-- Exact last-cell curvature including an arbitrary affine contribution. -/
def tailTwice (a q H B u v w : ℤ) :=
  u*w+v+q*w*(w-1)+cellBlockTwice a (H-w) (B+(a-q)*w-a*H)

theorem tail_curvature (a q H B u v w : ℤ) (hq : 0 < q) :
    let f := tailTwice a q H B u v
    f (w+2)-2*f (w+1)+f w = 2*((a-q)*(a-q-1)+2*q) ∧
    0 < f (w+2)-2*f (w+1)+f w := by
  dsimp only
  constructor
  · unfold tailTwice cellBlockTwice
    ring
  · have hp := three_cell_curvature_pos a q hq
    unfold tailTwice cellBlockTwice
    linarith only [hp]

/-- At most three values of H, with no restriction on the sign of B. -/
theorem tail_quotients (a D w B : ℤ) (ha : 0 < a) (hw : 0 ≤ w) (h : w < a)
    (hd : 0 ≤ D) (hu : D ≤ 2) :
    B/a ≤ (B+D*w)/a ∧ (B+D*w)/a ≤ B/a+2 := by
  have eq := Int.emod_add_mul_ediv B a
  have eq' := Int.emod_add_mul_ediv (B+D*w) a
  have r := Int.emod_nonneg B ha.ne'
  have r' := Int.emod_nonneg (B+D*w) ha.ne'
  have h₁ := Int.emod_lt_of_pos B ha
  have h₂ := Int.emod_lt_of_pos (B+D*w) ha
  constructor
  · by_contra he
    have hh : (B+D*w)/a+1 ≤ B/a := by omega
    linarith only [mul_le_mul_of_nonneg_left hh ha.le, r, h₂, eq, eq', mul_nonneg hd hw]
  · by_contra he
    have hh : B/a+3 ≤ (B+D*w)/a := by omega
    linarith only [mul_le_mul_of_nonneg_left hh ha.le, r', h₁, eq, eq',
      mul_le_mul_of_nonneg_right hu hw, h]

/-- Exact exchange polynomial for the tied fourth-power configurations. -/
def fourthTwice (n x z w H v : ℤ) :=
  let y := n-x-z
  let B := n^2+x
  let C := n*B+n*y+w
  let R := n^4-(n-1)*C-z*B
  let U := fun j l t => B*j*(j-1)+2*j*l+j*cellBlockTwice n n x+t
  C*(n-1)*(n-2)+2*(n-1)*(n^4-(n-1)*C)+
    (n-1)*U n (n*y+w) (cellBlockTwice n y w)+U z R (cellBlockTwice n (H-w) v)

set_option maxHeartbeats 800000 in
theorem fourth_exchange (n x z w H v : ℤ)
    (h : n*(H-w)+v = n^2-n*z-x*z-(n-1)*w) :
    fourthTwice n x z w H v = fourthTwice n z x w (H+z-x) v := by
  have hv : v = n^2-n*z-x*z-(n-1)*w-n*(H-w) := by linarith
  rw [hv]
  unfold fourthTwice cellBlockTwice
  ring

/-- Uniform margin for the transfer argument with an explicit error budget. -/
theorem centered_rounding {n : ℕ} (x : Fin n → ℝ) (b : ℝ)
    (zero : ∑ i, x i = 0) (spread : ∀ i j, x i-x j ≤ b)
    (margin : ((n:ℝ)-1)*b < n) (i : Fin n) : |x i| < 1 := by
  have aux : ∀ y : Fin n → ℝ, (∑ j, y j = 0) →
      (∀ j, y i-y j ≤ b) → y i < 1 := by
    intro y hy hb
    have h := sum_le_sum (s := univ) (f := fun j => y i-y j)
      (g := fun j => if i = j then 0 else b) (by
        intro j _
        by_cases e : i = j
        · simp [e]
        · simpa [e] using hb j)
    have eq : ∀ j : Fin n, (if i = j then 0 else b) = b - (if i = j then b else 0) := by
      intro j
      by_cases e : i = j <;> simp [e]
    simp_rw [eq] at h
    rw [sum_sub_distrib, sum_sub_distrib, hy] at h
    simp at h
    have hp : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    by_contra hn
    have he := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hp.le
    linarith only [he, h, margin]
  refine abs_lt.mpr ⟨?_,aux x zero (spread i)⟩
  have he := aux (fun j => -x j) (by rw [sum_neg_distrib,zero,neg_zero])
    (fun j => by linarith only [spread j i])
  linarith

/-- Finite product estimates with no lower band assumption. -/
theorem weak_product_growth {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (dt : D ≤ t) (v : Valid cs n) (b : All (fun x => |x-t| ≤ D) cs n) :
    |(n:ℝ)-t^(cs.length+1)| ≤ (2^(cs.length+1)-1)*D*t^cs.length := by
  induction cs generalizing n with
  | nil =>
    simp only [List.length_nil,zero_add,pow_one,pow_zero,mul_one]
    linarith only [show |(n:ℝ)-t| ≤ D from b]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    let x := (n:ℝ)/a
    have hx : 0 < x := div_pos (vp v) ha
    have he : (n:ℝ)-t^(cs.length+1+1) =
        x*((a:ℝ)-t^(cs.length+1))+(x-t)*t^(cs.length+1) := by
      have hh : x*a = n := by unfold x; field_simp
      rw [pow_succ t (cs.length+1)]
      linarith
    rw [List.length_cons,he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_pos (pow_pos ht _)]
    have h₁ := mul_le_mul (show x ≤ 2*t by linarith [(abs_le.mp (show |x-t| ≤ D from b.1)).2]) (ih hv b.2)
      (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show |x-t| ≤ D from b.1)
      (pow_pos ht (cs.length+1)).le
    apply (add_le_add h₁ h₂).trans
    rw [pow_succ (2:ℝ) (cs.length+1),pow_succ t cs.length]
    exact le_of_eq (by ring)

theorem weak_product_linear {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (dt : D ≤ t) (v : Valid cs n) (b : All (fun x => |x-t| ≤ D) cs n) :
    |(n:ℝ)-t^(cs.length+1)-(ratioSum cs n - (cs.length+1:ℝ)*t)*t^cs.length| * t
      ≤ 2^(cs.length+1)*D^2*t^cs.length := by
  induction cs generalizing n with
  | nil =>
    simp only [List.length_nil,zero_add,pow_one,pow_zero,mul_one,one_mul,
      Nat.cast_zero,ratioSum,sub_self,abs_zero,zero_mul]
    positivity
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    let x := (n:ℝ)/a
    let T := t^(cs.length+1)
    let e := (a:ℝ)-T-(ratioSum cs a-(cs.length+1:ℝ)*t)*t^cs.length
    have hh : x*a = n := by unfold x; field_simp
    rw [List.length_cons,ratioSum,Nat.cast_add,Nat.cast_one]
    have he : (n:ℝ)-t^(cs.length+1+1)-(x+ratioSum cs a-
        (cs.length+1+1:ℝ)*t)*t^(cs.length+1) =
        (x-t)*(a-T)+e*t := by
      unfold e T
      rw [pow_succ t (cs.length+1),pow_succ t cs.length]
      linarith only [hh]
    rw [he]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht.le).trans
    rw [abs_mul,abs_mul,abs_of_pos ht]
    have h₁ := mul_le_mul (show |x-t| ≤ D from b.1)
      (weak_product_growth ht hd dt hv b.2) (abs_nonneg _) hd
    have h₂ : |e| * t ≤ 2^(cs.length+1)*D^2*t^cs.length := ih hv b.2
    rw [pow_succ (2:ℝ) (cs.length+1),pow_succ t cs.length]
    apply (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) ht.le).trans
    linarith only [show 0 ≤ D^2*t^cs.length*t by positivity]

theorem weak_coin_linear {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (dt : D ≤ t) (v : Valid cs n) (b : All (fun x => |x-t| ≤ D) cs n)
    (i j : ℕ) (h : i+j+1 = cs.length) :
    |((cs[i]'(by omega)):ℝ)-t^(j+1)-prefixShift cs i t*t^j| * t ≤
      2^(j+1)*D^2*t^j := by
  induction cs generalizing n i with
  | nil => simp at h
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      have e : j = cs.length := by omega
      subst j
      simpa [prefixShift] using weak_product_linear ht hd dt hv b.2
    | succ i =>
      simpa [prefixShift] using ih hv b.2 i (by omega)

/-- For a square the dual quotient-cell constraints force the two
indices to be the neighboring integers l and l+1. -/
theorem square_pair {l a b : ℕ} (hl : 3 ≤ l) (h : Cell (l^2) a b)
    (opt : Optimal (l^2) 2 [a]) :
    (a = l ∧ b = l+1) ∨ (a = l+1 ∧ b = l) := by
  obtain ⟨hd,ho⟩ := dual h opt
  have ab := cell_balanced h opt
  have ba := cell_balanced hd ho
  have hi := h.2.2.2.2
  have lo := h.2.2.2.1
  have lo' := hd.2.2.2.1
  have small : (l-1)*(l+1) < l^2 := by
    have eq : l-1+1 = l := by omega
    nlinarith only [congrArg (fun z : ℕ => z*(l+1)) eq]
  have al : l ≤ a := by
    by_contra he
    have hh := Nat.mul_le_mul (by omega : a ≤ l-1) (by omega : b ≤ l+1)
    rw [Nat.mul_comm a b] at hh
    omega
  have bl : l ≤ b := by
    by_contra he
    have hh := Nat.mul_le_mul (by omega : b ≤ l-1) (by omega : a ≤ l+1)
    omega
  have big : l^2 < l*(l+1) := by nlinarith
  have au : a ≤ l+1 := by
    by_contra he
    have hh := Nat.mul_le_mul (by omega : l+1 ≤ a-1) bl
    rw [Nat.mul_comm (l+1) l] at hh
    omega
  have bu : b ≤ l+1 := by
    by_contra he
    have hh := Nat.mul_le_mul (by omega : l+1 ≤ b-1) al
    rw [Nat.mul_comm (l+1) l] at hh
    omega
  by_cases e : a = l
  · have ne : b ≠ l := by
      intro f
      rw [e,f, pow_two] at hi
      omega
    omega
  · have be : b = l := by
      by_contra he
      have hh' := Nat.mul_le_mul (by omega : l ≤ a-1) (by omega : l+1 ≤ b)
      omega
    omega

theorem square_winners (l : ℕ) (hl : 3 ≤ l) :
    Optimal (l^2) 2 [l] ∧ Optimal (l^2) 2 [l+1] := by
  obtain ⟨cs,_,hopt⟩ := exists_optimal (l^2) 2 (by decide) (by nlinarith)
  obtain ⟨a,ha⟩ : ∃ a, cs = [a] := by
    cases cs with
    | nil => simp [Optimal] at hopt
    | cons a tail =>
      cases tail with
      | nil => exact ⟨a,rfl⟩
      | cons d tail => have := hopt.2.1; simp at this
  subst cs
  have h := cell_of (show 2 ≤ a from hopt.1.1) (show a ≤ l^2 from hopt.1.2.1)
  have ho := (dual h hopt).2
  rcases square_pair hl h hopt with ⟨e,f⟩ | ⟨e,f⟩
  · rw [f] at ho
    rw [e] at hopt
    exact ⟨hopt,ho⟩
  · rw [f] at ho
    rw [e] at hopt
    exact ⟨ho,hopt⟩

/-- A discrete quadratic minimizer is one of the two clipped neighbors
of the vertex. The vertex lies between p and p+1 by cross multiplication. -/
theorem clipped_vertex (A B C l r p x : ℤ)
    (ha : 0 < A) (hl : l ≤ x) (hr : x ≤ r)
    (hp : 2*A*p ≤ -B) (hp' : -B ≤ 2*A*(p+1))
    (mini : ∀ y : ℤ, l ≤ y → y ≤ r → A*x^2+B*x+C ≤ A*y^2+B*y+C) :
    x = max l (min r p) ∨ x = max l (min r (p+1)) := by
  have low : x = r ∨ p ≤ x := by
    by_contra he
    have h := mini (x+1) (by omega) (by omega)
    have m := mul_le_mul_of_nonneg_left (by omega : x+1 ≤ p)
      (show 0 ≤ 2*A by omega)
    linarith only [m,ha,h,hp]
  have high : x = l ∨ x ≤ p+1 := by
    by_contra he
    have h := mini (x-1) (by omega) (by omega)
    have m := mul_le_mul_of_nonneg_left (by omega : p+1 ≤ x-1)
      (show 0 ≤ 2*A by omega)
    linarith only [m,ha,h,hp']
  omega

/-- Integer gap used to exclude all but three near-cube cells. -/
theorem near_cube_gap (i j : ℤ)
    (low : 8*i^2+8*i*j+8*j^2+6*j ≤ 2) :
    (i=0 ∧ j=0) ∨ ((i=0 ∨ i=1) ∧ j= -1) := by
  have h : j=0 ∨ j= -1 := by
    have hh := sq_nonneg (2*i+j)
    by_contra he
    by_cases hj : 1 ≤ j
    · nlinarith only [low,hh,hj,sq_nonneg j]
    · have h' : j ≤ -2 := by omega
      nlinarith only [low,hh,h',sq_nonneg (j+2)]
  rcases h with h | h <;> subst j
  · have hi : i=0 := by
      by_contra he
      rcases lt_or_gt_of_ne he with h | h
      · nlinarith [sq_nonneg (i+1)]
      · nlinarith [sq_nonneg (i-1)]
    omega
  · have hi : i=0 ∨ i=1 := by
      by_contra he
      by_cases h : i ≤ -1
      · nlinarith [sq_nonneg i]
      · have : 2 ≤ i := by omega
        nlinarith [sq_nonneg (i-2)]
    omega

theorem endpoint_bound {cs : List ℕ} {a : ℕ} (v : Valid cs a) :
    0 ≤ shifted cs a - mean cs a ∧
    shifted cs a - mean cs a ≤ ratioSum cs a / a := by
  rw [shift_diff, add_sub_cancel_left]
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by positivity)⟩
  cases cs with
  | nil => simp [greedy,ratioSum]
  | cons d cs =>
    have hv := valid_up v.2.2 (Nat.sub_le d 1)
    have hd := vp hv
    have hu : (↑(a/d):ℝ) ≤ (a:ℝ)/d := (le_div_iff₀ hd).mpr
      (by exact_mod_cast Nat.div_mul_le_self a d)
    rw [greedy, ratioSum, Nat.cast_add]
    exact add_le_add hu (greedy_le_ratioSum hv (Nat.mod_lt a (by exact_mod_cast hd)))

/-- The actual, untruncated divisible witness. -/
def radixList (b : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => b^(j+1) :: radixList b j

theorem radix_valid (b j M : ℕ) (hb : 2 ≤ b) (hM : b^j ≤ M) :
    Valid (radixList b j) M ∧ (radixList b j).length = j := by
  induction j generalizing M with
  | zero => simpa [radixList,Valid] using hM
  | succ j ih =>
    have hp : 0 < b^j := pow_pos (by omega) _
    have h : b^j*2 ≤ b^(j+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hb
    obtain ⟨hv,hl⟩ := ih (b^(j+1)-1) (by omega)
    rw [radixList,List.length_cons,hl]
    exact ⟨⟨by omega,hM,hv⟩,rfl⟩

theorem radix_total (b j L : ℕ) (hb : 2 ≤ b) (hl : L ≤ b^(j+1)) :
    2*(total (radixList b j) L : ℝ) ≤ ((j : ℝ)+1)*(b-1 : ℝ)*L := by
  induction j generalizing L with
  | zero =>
    rw [pow_one] at hl
    have h : (L : ℝ) ≤ b := by exact_mod_cast hl
    rw [radixList,unit_total, tri_real, Nat.cast_zero]
    nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ L by positivity)]
  | succ j ih =>
    let a := b^(j+1)
    have ha : 0 < a := pow_pos (by omega) _
    have htop : L ≤ a*b := by rwa [pow_succ b (j+1)] at hl
    have h₁ := mul_le_mul_of_nonneg_left (ih a le_rfl)
      (show (0 : ℝ) ≤ (L/a : ℕ) by positivity)
    have h₂ := ih (L%a) (Nat.mod_lt L ha).le
    have h₃ := digit_upper L a b ha htop
    have hn : (L : ℝ) = (a : ℝ)*(L/a : ℕ)+(L%a : ℕ) := by
      exact_mod_cast (Nat.div_add_mod L a).symm
    rw [radixList, blocks _ a L ha]
    push_cast
    linarith only [h₁,h₂,h₃,congrArg (fun z : ℝ => ((j : ℝ)+1)*(b-1 : ℝ)*z) hn]

theorem radix_power (b t : ℝ) (ht : 0 ≤ t) (hb : t ≤ b) (hu : b ≤ t+1) (j : ℕ) :
    b^(j+1) ≤ t^(j+1) + ((j:ℝ)+1)*b^j := by
  have hp := ht.trans hb
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right ih ht
    have h' := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ ((j:ℝ)+1)*b^j by positivity)
    have he := mul_le_mul_of_nonneg_left hu (pow_nonneg hp (j+1))
    rw [pow_succ b (j+1),pow_succ t (j+1),Nat.cast_add,Nat.cast_one]
    rw [pow_succ b j] at he h ⊢
    linarith only [h,h',he]

/-- Comparison with an actual chain of powers at the manuscript threshold.
The lower bound follows from optimality, the upper from the uniform theorem. -/
theorem radix_premium {cs : List ℕ} {j N : ℕ} {t : ℝ}
    (ht : 2*((j:ℝ)+1) ≤ t) (root : t^(j+1) = N) (opt : Optimal N (j+1) cs) :
    ∃ b : ℕ, 2 ≤ b ∧ Valid (radixList b j) N ∧ (radixList b j).length = j ∧
      0 ≤ mean (radixList b j) N - mean cs N ∧
      mean (radixList b j) N - mean cs N ≤ (j:ℝ)+1-1/2 := by
  let b := ⌊t⌋₊+1
  have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht0 : 0 ≤ t := by linarith
  have hb : 2 ≤ b := by
    have h : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht1)
    unfold b
    omega
  have hu : (b:ℝ) ≤ t+1 := by
    unfold b
    push_cast
    linarith [Nat.floor_le ht0]
  have hlo : t ≤ (b:ℝ) := by
    unfold b
    push_cast
    exact (Nat.lt_floor_add_one t).le
  have hn : N ≤ b^(j+1) := by
    have he := pow_le_pow_left₀ ht0 hlo (j+1)
    rw [root] at he
    exact_mod_cast he
  have hm : b^j ≤ N := by
    have he := radix_power b t ht0 hlo hu j
    rw [root,pow_succ] at he
    have hx : (j:ℝ)+2 ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ (b:ℝ)^j by positivity)
    have hz : (b:ℝ)^j ≤ N := by linarith only [he,hy]
    exact_mod_cast hz
  obtain ⟨hv,hl⟩ := radix_valid b j N hb hm
  have hp := vp hv
  have hv' : j+1 ≤ N := by
    cases j with
    | zero => simpa using hm
    | succ i => exact (room b hb i).trans hm
  have lower := (uniform_optimum (by omega) hv' ht1 root opt).1
  push_cast at lower
  refine ⟨b,hb,hv,hl,sub_nonneg.mpr ?_,?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 _ hv (by omega)) hp.le
  · have hh := radix_total b j N hb hn
    have hf : mean (radixList b j) N ≤ ((j:ℝ)+1)*t/2 := by
      unfold mean
      rw [div_le_iff₀ hp]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (show 0 ≤ (j:ℝ)+1 by positivity)) hp.le
      linarith only [hh,h]
    linarith only [hf,lower]

/-- Uniform loss budget under the same threshold as oscillation. -/
def phaseBudget (m : ℕ) (t : ℝ) :=
  U m/t + errK m*(width m+1)/t

theorem mass_nonneg {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    0 ≤ mass cs n := by
  induction cs generalizing n with
  | nil => simp [mass]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    rw [mass_cons]
    exact add_nonneg (frac_mem (vp hv) n).1 (ih hv)

/-- Expansion of the sum of phase losses with its nonnegative slack. -/
theorem phase_variance (cs : List ℕ) (n : ℕ) (hp : 0 < (cs.length:ℝ)) :
    phaseSum cs n = (cs.length:ℝ)/4 -
      (mass cs n - (cs.length:ℝ)/2)^2/cs.length -
      ∑ i, (phases cs n i - mass cs n/cs.length)^2 := by
  have hs : ∑ i, phases cs n i = (cs.length:ℝ)*(mass cs n/cs.length) := by
    change mass cs n = _
    field_simp
  unfold phaseSum P
  rw [phase_identity _ _ hs]
  have hh : (cs.length:ℝ)*(mass cs n/cs.length)*(1-mass cs n/cs.length) =
      (cs.length:ℝ)/4 - (mass cs n-(cs.length:ℝ)/2)^2/cs.length := by
    field_simp
    ring
  rw [hh]

set_option maxHeartbeats 800000 in
/-- The optimizer, not an arbitrary near-maximal phase vector, supplies
the variance, energy and squared integer-sum bounds simultaneously. -/
theorem optimizer_phase {cs : List ℕ} {n : ℕ} {t : ℝ}
    (hm : 2 ≤ cs.length) (hn : cs.length+1 ≤ n) (ht : threshold cs.length ≤ t)
    (root : t^(cs.length+1) = n) (opt : Optimal n (cs.length+1) cs) :
    let m : ℝ := cs.length
    let z := energy t cs n
    let B := mass cs n
    let ε := phaseBudget cs.length t
    let δ := center cs.length t
    0 ≤ z ∧ z ≤ 4*ε ∧
    (∑ i, (phases cs n i - B/m)^2) ≤ 2*ε ∧
    δ^2-z ≤ (B-m/2)^2 ∧ (B-m/2)^2 ≤ δ^2+2*m*ε ∧
    ∃ ℓ : ℤ, ratioSum cs n = B+ℓ ∧
      ((m+1)*t-m/2-ℓ)^2 ≤ δ^2+2*m*ε+16*ε^2 := by
  dsimp only
  have ht8 := (max_le_iff.mp ht).1
  have hp : 0 < t := by linarith
  have h2 : (2:ℝ) ≤ cs.length := by exact_mod_cast hm
  have hpos : (0:ℝ) < cs.length := by linarith
  have b := optimal_band hm hn ht root opt
  have hw := (spread_nn t cs n).trans (oscillation hm hn ht root opt).1
  have hz := (energy_bounds hp (by norm_num : (0:ℝ) ≤ 2) opt.1
    (b.imp fun _ hx => hx.2.1)).1
  have hu := direct_upper hm ht8 (max_le_iff.mp (max_le_iff.mp ht).2).1 root opt
  have hl := direct_lower hp hw opt.1 b root hm
  have he : energy t cs n ≤ 4*phaseBudget cs.length t := by
    unfold phaseBudget
    linarith only [hu,hl]
  have ha := (abs_le.mp (approx_cost hp hw opt.1 b root)).1
  rw [phase_variance cs n hpos] at ha
  obtain ⟨ℓ,hℓ⟩ := mass_int opt.1
  have eq : mass cs n - (cs.length:ℝ)/2 - energy t cs n =
      ((cs.length+1:ℝ)*t - (cs.length:ℝ)/2) - ℓ := by
    rw [root_energy hp opt.1 root,hℓ]
    ring
  have rep : (center cs.length t)^2 ≤
      (mass cs n - (cs.length:ℝ)/2 - energy t cs n)^2 := by
    rw [eq]
    exact sq_le_sq.mpr (round_le _ ℓ)
  have hc : (center cs.length t)^2 ≤ 1/4 := by
    have hh := center_bound cs.length t
    nlinarith [sq_abs (center cs.length t),abs_nonneg (center cs.length t)]
  have hs := phase_shift _ _ _ hz hc rep
  let V := ∑ i, (phases cs n i - mass cs n/(cs.length:ℝ))^2
  have hV : 0 ≤ V := sum_nonneg (fun _ _ => sq_nonneg _)
  have loss : (mass cs n-(cs.length:ℝ)/2)^2/(cs.length:ℝ) + V + energy t cs n ≤
      (center cs.length t)^2/(cs.length:ℝ) + 2*phaseBudget cs.length t := by
    unfold target at hu
    rw [show (center cs.length t)^2/(2*cs.length:ℝ) =
      (center cs.length t)^2/(cs.length:ℝ)/2 by ring] at hu
    unfold V phaseBudget
    linarith only [ha,hu]
  have hmul := mul_le_mul_of_nonneg_right loss hpos.le
  simp only [add_mul,div_mul_cancel₀ _ hpos.ne'] at hmul
  refine ⟨hz,he,?_,by linarith only [hs],?_,ℓ,hℓ,?_⟩
  · change V ≤ _
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hmul,hs,mul_nonneg (sub_nonneg.mpr h2) hz,hz]
  · linarith only [hmul,mul_nonneg hV hpos.le,mul_nonneg hz hpos.le]
  · rw [← eq]
    have hsq := pow_le_pow_left₀ hz he 2
    linarith only [hmul,hsq,mul_nonneg (mass_nonneg opt.1) hz,mul_nonneg hV hpos.le]

/-- The selected integer is the sum of the actual quotient digits. -/
def firstRow : List ℕ → ℕ → ℕ
  | [], n => n
  | a::cs, n => n/a + firstRow cs a

theorem first_row_mass {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    ratioSum cs n = mass cs n + (firstRow cs n : ℝ) := by
  induction cs generalizing n with
  | nil => simp [ratioSum,mass,firstRow]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    rw [ratioSum,firstRow,mass_cons,frac_eq (vp hv),ih hv,Nat.cast_add]
    ring

theorem optimizer_sum_filter {cs : List ℕ} {n : ℕ} {t : ℝ}
    (hm : 2 ≤ cs.length) (hn : cs.length+1 ≤ n) (ht : threshold cs.length ≤ t)
    (root : t^(cs.length+1) = n) (opt : Optimal n (cs.length+1) cs) :
    (((cs.length:ℝ)+1)*t-(cs.length:ℝ)/2-firstRow cs n)^2 ≤
      (center cs.length t)^2 + 2*(cs.length:ℝ)*phaseBudget cs.length t +
      16*(phaseBudget cs.length t)^2 := by
  obtain ⟨_,_,_,_,_,ℓ,e,h⟩ := optimizer_phase hm hn ht root opt
  have he : (firstRow cs n : ℝ) = ℓ := by
    linarith only [e,first_row_mass opt.1]
  rw [he]
  exact h

theorem absolute_product_cap {ι : Type} (s : Finset ι) (g : ι → ℝ)
    (B : ℝ) (hb : 0 ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B) :
    |∏ i ∈ s, g i| ≤ B^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,abs_mul,card_insert_of_notMem ha,pow_succ,mul_comm (B^s.card)]
    exact mul_le_mul (hg a (mem_insert_self _ _))
      (ih (fun i hi => hg i (Finset.mem_insert.mpr (Or.inr hi)))) (abs_nonneg _) hb

/-- Uniform error when replacing all factors of a denomination product.
Multiplication by B avoids a truncated exponent at the empty product. -/
theorem simultaneous_product {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (B δ : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B)
    (diff : ∀ i ∈ s, |f i-g i| ≤ δ) :
    |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)| * B ≤ s.card*δ*B^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have sub : s ⊆ insert a s := fun _ h => Finset.mem_insert.mpr (Or.inr h)
    have prev := ih (fun i h => hf i (sub h)) (fun i h => hg i (sub h))
      (fun i h => diff i (sub h))
    have cap : |∏ i ∈ s, g i| ≤ B^s.card := by
      exact absolute_product_cap s g B hb (fun i hi => hg i (sub hi))
    have first := mul_le_mul (hf a (mem_insert_self _ _))
      (le_refl |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)|) (abs_nonneg _) hb
    have second := mul_le_mul (diff a (mem_insert_self _ _)) cap (abs_nonneg _) hd
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [show f a*(∏ i ∈ s, f i)-g a*(∏ i ∈ s, g i) =
        f a*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))+(f a-g a)*(∏ i ∈ s, g i) by ring]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hb).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right (add_le_add first second) hb,
      mul_le_mul_of_nonneg_right prev hb]

def signedEnvelope : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n =>
      (1/8+ratioSum cs a/4)/((n:ℝ)/a)+signedEnvelope cs a

theorem absolute_envelope {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    |mean cs n - (ratioSum cs n - (cs.length+1:ℝ))/2| ≤ signedEnvelope cs n := by
  rw [signed_total cs n v,add_sub_cancel_left]
  induction cs generalizing n with
  | nil => simp [errorSum,signedEnvelope]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    have hn := vp v
    rw [errorSum,signedEnvelope]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (ih hv)
    change |J cs a n / n| ≤ _
    rw [abs_div,abs_of_pos hn,div_div_eq_mul_div,mul_comm (1/8+ratioSum cs a/4) (a:ℝ)]
    exact div_le_div_of_nonneg_right (J_ratioSum hv n) hn.le

/-- At the final rounding step, absorb the perturbation and a uniform
comparison error. This uses all paired exchanges in both directions. -/
theorem transfer_rounding {n : ℕ} (x : Fin n → ℝ) (s ε : ℝ)
    (hs : 1 ≤ s) (size : (n:ℝ) = s+2)
    (sumzero : ∑ i, x i = 0)
    (small : 8*s*(s+1)*ε < 7*s-1)
    (exchange : ∀ i j, 0 ≤ ((x i-1)^2+(x j+1)^2-(x i)^2-(x j)^2)/2
      + 1/(8*s) + ε) (i : Fin n) : |x i| < 1 := by
  refine centered_rounding x (1+1/(8*s)+ε) sumzero ?_ ?_ i
  · intro j k
    have h := exchange j k
    rw [lattice_transfer_energy] at h
    linarith
  · have hp : 0 < 8*s := by linarith
    rw [size]
    apply (mul_lt_mul_iff_left₀ hp).mp
    have he : 1/(8*s)*(8*s) = 1 := div_mul_cancel₀ _ hp.ne'
    have hh := congrArg (fun z : ℝ => (s+1)*z) he
    linarith only [small,hh]

end Coins
