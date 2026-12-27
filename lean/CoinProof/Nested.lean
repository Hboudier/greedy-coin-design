import CoinProof.Control
import CoinProof.Bounds

noncomputable section
namespace Coins

theorem greedy_bound {cs : List ℕ} {n L : ℕ} (v : Valid cs L) (hn : n < L)
    {b : ℝ} (h : All (fun x => x ≤ b) cs L) :
    (greedy cs n : ℝ) ≤ (cs.length+1 : ℝ)*b := by
  induction cs generalizing n L with
  | nil =>
    simp only [greedy,List.length_nil,Nat.cast_zero,zero_add,one_mul]
    exact le_trans (by exact_mod_cast hn.le : (n:ℝ) ≤ L) h
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < 2) v.1
    have hu : (↑(n/a) : ℝ) ≤ (L:ℝ)/a := by
      rw [le_div_iff₀ (vp hv)]
      exact_mod_cast (Nat.div_mul_le_self n a).trans hn.le
    rw [greedy,List.length_cons]
    push_cast
    linarith only [hu.trans h.1, ih hv (Nat.mod_lt n ha) h.2]

theorem total_bound {cs : List ℕ} {L : ℕ} (v : Valid cs L)
    {b : ℝ} (h : All (fun x => x ≤ b) cs L) (n : ℕ) (hn : n ≤ L) :
    (total cs n : ℝ) ≤ n*((cs.length+1 : ℝ)*b) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    push_cast
    linarith only [ih (by omega), greedy_bound v hn h]

def J (cs : List ℕ) (a L : ℕ) : ℝ :=
  let r : ℝ := ↑(L%a)
  r*(a-r)/(2*a)+(total cs (L%a) : ℝ)-r*mean cs a

theorem J_bound {cs : List ℕ} {a : ℕ} (v : Valid cs a)
    {b : ℝ} (h : All (fun x => x ≤ b) cs a) (L : ℕ) :
    |J cs a L| ≤ (a:ℝ)*(1+(cs.length+1:ℝ)*b) := by
  have ha := vp v
  have hr := Nat.mod_lt L (show 0 < a by exact_mod_cast ha)
  have he : (↑(L%a) : ℝ) ≤ a := by exact_mod_cast hr.le
  have hp : (0 : ℝ) ≤ (L%a : ℕ) := by positivity
  have ht := total_bound v h a le_rfl
  have hm : (↑(L%a):ℝ)*mean cs a ≤ total cs a := by
    refine le_trans (mul_le_mul_of_nonneg_right he (mean_nn cs a)) ?_
    unfold mean
    field_simp
    exact le_rfl
  have hu : (↑(L%a) : ℝ)*((a:ℝ)-(L%a : ℕ))/(2*a) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr he)]
  have hs : (0:ℝ) ≤ (↑(L%a) : ℝ)*((a:ℝ)-(L%a : ℕ))/(2*a) :=
    div_nonneg (mul_nonneg hp (sub_nonneg.mpr he)) (by positivity)
  have hn : (total cs (L%a):ℝ) ≤ total cs a := by exact_mod_cast monotone_total cs hr.le
  unfold J
  dsimp only
  rw [abs_le]
  constructor
  · linarith [show (0:ℝ) ≤ total cs (L%a) by positivity]
  · linarith [mul_nonneg hp (mean_nn cs a)]

theorem nested_prefix (cs : List ℕ) (a L : ℕ) (ha : 0 < a) :
    (total (a::cs) L : ℝ) =
      (L:ℝ)^2/(2*a)-L/2+(L:ℝ)*mean cs a+J cs a L := by
  by_cases hl : L = 0
  · simp [hl,J,total]
  have h := signed_step cs a L ha (by omega)
  change (total (a::cs) L : ℝ)/L = mean cs a + ((L:ℝ)/a-1)/2 + J cs a L/L at h
  have hp : (0:ℝ) < L := by exact_mod_cast (Nat.pos_of_ne_zero hl)
  have hp' : (0:ℝ) < a := by exact_mod_cast ha
  field_simp at h ⊢
  linarith

end Coins

