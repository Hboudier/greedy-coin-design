import CoinProof.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Coins

theorem valid_up {cs : List ℕ} {a b : ℕ} (h : Valid cs a) (le : a ≤ b) :
    Valid cs b := by
  cases cs <;> simp only [Valid] at h ⊢
  · omega
  · exact ⟨h.1,h.2.1.trans le,h.2.2⟩

theorem vp {cs : List ℕ} {n : ℕ} (h : Valid cs n) : 0 < (n : ℝ) := by
  suffices 0 < n by exact_mod_cast this
  cases cs <;> simp only [Valid] at h <;> omega

def All (P : ℝ → Prop) : List ℕ → ℕ → Prop
  | [], n => P n
  | a::cs, n => P ((n : ℝ)/a) ∧ All P cs a

theorem All.imp {P Q : ℝ → Prop} {cs : List ℕ} {n : ℕ}
    (h : All P cs n) (f : ∀ x, P x → Q x) : All Q cs n := by
  induction cs generalizing n with
  | nil => exact f _ h
  | cons a cs ih => exact ⟨f _ h.1, ih h.2⟩

def spread (t : ℝ) : List ℕ → ℕ → ℝ
  | [], n => |(n : ℝ)-t|
  | a::cs, n => max |(n : ℝ)/a-t| (spread t cs a)

theorem spread_le {t D : ℝ} {cs : List ℕ} {n : ℕ} :
    spread t cs n ≤ D ↔ All (fun x => |x-t| ≤ D) cs n := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih => rw [spread, max_le_iff, All, ih]

theorem spread_nn (t : ℝ) (cs : List ℕ) (n : ℕ) : 0 ≤ spread t cs n := by
  cases cs with
  | nil => exact abs_nonneg _
  | cons => exact le_trans (abs_nonneg _) (le_max_left _ _)

def gap (t x : ℝ) := x-t-t*Real.log (x/t)

theorem gap_bounds {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    0 ≤ gap t x ∧ (x-t)^2 ≤ 2*(x+t)*gap t x ∧ gap t x ≤ (x-t)^2/x := by
  have hp := div_pos hx ht
  have hf := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) ht.le
  have he : t*(x/t-1) = x-t := by field_simp
  have hg : 0 ≤ gap t x := by unfold gap; linarith
  refine ⟨hg,?_,?_⟩
  · let y := Real.sqrt (x/t)
    have hy : 0 < y := Real.sqrt_pos.2 hp
    have hs : y^2 = x/t := Real.sq_sqrt hp.le
    have he' : x = t*y^2 := by rw [hs]; field_simp
    have hl := Real.log_le_sub_one_of_pos hy
    have hl' : Real.log (x/t) = 2*Real.log y := by
      rw [← hs, Real.log_pow]; norm_num
    have h₁ : t*(y-1)^2 ≤ gap t x := by
      unfold gap
      rw [hl']
      linarith [mul_le_mul_of_nonneg_left hl ht.le]
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(x+t)))
    rw [he']
    nlinarith only [sq_nonneg (t*(y-1)^2)]
  · have hl := Real.log_le_sub_one_of_pos (div_pos ht hx)
    rw [Real.log_div ht.ne' hx.ne'] at hl
    unfold gap
    rw [Real.log_div hx.ne' ht.ne',le_div_iff₀ hx]
    have h := mul_le_mul_of_nonneg_right hl (mul_pos ht hx).le
    rw [sub_mul (t/x) 1, show t/x*(t*x) = t^2 by field_simp] at h
    linarith

def energy (t : ℝ) : List ℕ → ℕ → ℝ
  | [], n => gap t n
  | a::cs, n => gap t ((n : ℝ)/a) + energy t cs a

theorem energy_eq {t : ℝ} (ht : 0 < t) {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    energy t cs n = ratioSum cs n - (cs.length+1 : ℝ)*t -
      t*(Real.log n - (cs.length+1 : ℝ)*Real.log t) := by
  have hn := vp v
  induction cs generalizing n with
  | nil => simp [energy,ratioSum,gap,Real.log_div hn.ne' ht.ne']
  | cons a cs ih =>
    obtain ⟨ha,_,hv⟩ := v
    have va := valid_up hv (Nat.sub_le a 1)
    have h := vp va
    rw [energy, ratioSum, ih va h, gap, Real.log_div (div_pos hn h).ne' ht.ne',
      Real.log_div hn.ne' h.ne', List.length_cons]
    push_cast
    ring

theorem root_energy {t : ℝ} (ht : 0 < t) {cs : List ℕ} {n : ℕ} (v : Valid cs n)
    (root : t^(cs.length+1) = n) :
    energy t cs n = ratioSum cs n - (cs.length+1 : ℝ)*t := by
  have h := congrArg Real.log root
  rw [Real.log_pow] at h
  push_cast at h
  rw [energy_eq ht v, ← h]
  ring

theorem energy_bounds {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    {cs : List ℕ} {n : ℕ} (v : Valid cs n) (b : All (fun x => x ≤ B*t) cs n) :
    0 ≤ energy t cs n ∧ (spread t cs n)^2 ≤ 2*(B+1)*t*energy t cs n := by
  have step (x : ℝ) (hx : 0 < x) (hb : x ≤ B*t) :
      0 ≤ gap t x ∧ |x-t|^2 ≤ 2*(B+1)*t*gap t x := by
    obtain ⟨hg,hu,_⟩ := gap_bounds ht hx
    rw [sq_abs]
    exact ⟨hg,hu.trans (mul_le_mul_of_nonneg_right (by linarith) hg)⟩
  induction cs generalizing n with
  | nil => exact step n (vp v) b
  | cons a cs ih =>
    have hn := vp v
    obtain ⟨_,_,hv⟩ := v
    have va := valid_up hv (Nat.sub_le a 1)
    obtain ⟨h₁,h₂⟩ := step _ (div_pos hn (vp va)) b.1
    obtain ⟨h₃,h₄⟩ := ih va b.2
    rw [energy,spread]
    refine ⟨add_nonneg h₁ h₃,?_⟩
    rcases max_choice |(n : ℝ)/a-t| (spread t cs a) with e|e
    · rw [e]
      exact h₂.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₃) (by positivity))
    · rw [e]
      exact h₄.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁) (by positivity))

end Coins
