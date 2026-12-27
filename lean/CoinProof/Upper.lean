import CoinProof.Signed
import Mathlib.Tactic.Positivity

namespace Coins

theorem digit_upper (L a b : ℕ) (ha : 0 < a) (hL : L ≤ a*b) :
    2*((a : ℝ)*tri (L/a)+(L/a : ℕ)*(↑(L%a) : ℝ)) ≤ ((b : ℝ)-1)*L := by
  let q := L / a
  let r := L % a
  have hn : (L : ℝ) = (a : ℝ)*q+r := by exact_mod_cast (Nat.div_add_mod L a).symm
  have hq : q ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha
    exact Nat.le_trans (Nat.mul_div_le L a) hL
  have ht := congrArg (fun z : ℝ => (a : ℝ)*z) (tri_real q)
  change 2*((a : ℝ)*tri q + (q : ℝ)*r) ≤ ((b : ℝ)-1)*L
  rcases Nat.eq_or_lt_of_le hq with he | hl
  · have h : (L : ℝ) ≤ (a : ℝ)*q := by rw [he]; exact_mod_cast hL
    have hr : (0 : ℝ) ≤ r := by positivity
    have hz : (r : ℝ) = 0 := by linarith
    rw [← he, hz, hn, hz]
    linarith only [ht]
  · have h : (q : ℝ)+1 ≤ b := by exact_mod_cast hl
    have hr : (r : ℝ) ≤ a := by exact_mod_cast (Nat.mod_lt L ha).le
    have h₁ := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ L by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ q by positivity)
    linarith only [ht,hn,h₁,h₂,congrArg (fun z : ℝ => (q : ℝ)*z) hn]

theorem room (b : ℕ) (hb : 2 ≤ b) (j : ℕ) : j+2 ≤ b^(j+1) := by
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    rw [pow_succ b (j+1)]
    have := Nat.mul_le_mul ih hb
    omega

/-- Truncate the powers from above to leave room for every denomination. -/
theorem geometric (b : ℕ) (hb : 2 ≤ b) (j M : ℕ) (hM : j+1 ≤ M) :
    ∃ cs, Valid cs M ∧ cs.length = j ∧
      ∀ L : ℕ, L ≤ M+1 → L ≤ b^(j+1) →
      2*(total cs L : ℝ) ≤ ((j : ℝ)+1)*(b-1 : ℝ)*L := by
  induction j generalizing M with
  | zero =>
    refine ⟨[],hM,rfl,?_⟩
    intro L _ hl
    rw [pow_one] at hl
    have h : (L : ℝ) ≤ b := by exact_mod_cast hl
    rw [unit_total, tri_real, Nat.cast_zero]
    nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ L by positivity)]
  | succ j ih =>
    let a := min M (b^(j+1))
    have ha : j+2 ≤ a := Nat.le_min.mpr ⟨hM,room b hb j⟩
    have hm : a ≤ M := Nat.min_le_left _ _
    have hp : a ≤ b^(j+1) := Nat.min_le_right _ _
    obtain ⟨cs,hv,hlen,hu⟩ := ih (a-1) (by omega)
    refine ⟨a::cs,⟨by omega,hm,hv⟩,by simp [hlen],?_⟩
    intro L hL hpow
    have ha0 : 0 < a := by omega
    have htop : L ≤ a*b := by
      unfold a
      rcases Nat.le_total M (b^(j+1)) with hh | hh
      · rw [Nat.min_eq_left hh]
        have := Nat.mul_le_mul_left M hb
        omega
      · rw [Nat.min_eq_right hh]
        rwa [pow_succ b (j+1)] at hpow
    have hr := Nat.mod_lt L ha0
    have h₁ := mul_le_mul_of_nonneg_left (hu a (by omega) hp)
      (show (0 : ℝ) ≤ (L/a : ℕ) by positivity)
    have h₂ := hu (L%a) (by omega) (by omega)
    have h₃ := digit_upper L a b ha0 htop
    have hn : (L : ℝ) = (a : ℝ)*(L/a : ℕ)+(L%a : ℕ) := by
      exact_mod_cast (Nat.div_add_mod L a).symm
    rw [blocks cs a L ha0]
    push_cast
    linarith only [h₁,h₂,h₃,congrArg (fun z : ℝ => ((j : ℝ)+1)*(b-1 : ℝ)*z) hn]

end Coins
