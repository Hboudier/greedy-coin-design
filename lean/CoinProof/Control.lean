import CoinProof.Energy

noncomputable section
namespace Coins

theorem mean_nn (cs : List ℕ) (n : ℕ) : 0 ≤ mean cs n := by unfold mean; positivity

theorem step_control {cs : List ℕ} {a n : ℕ} (v : Valid (a::cs) n) :
    mean cs a ≤ 2*mean (a::cs) n ∧
    (n : ℝ)/a ≤ 2*mean (a::cs) n+1 ∧
    -(mean cs a / ((n : ℝ)/a)) ≤ correction cs a n := by
  have hn := vp v
  obtain ⟨ha,han,hv⟩ := v
  have h := vp (valid_up hv (Nat.sub_le a 1))
  have ha0 : 0 < a := by omega
  have hr : (↑(n%a) : ℝ) ≤ a := by exact_mod_cast (Nat.mod_lt n ha0).le
  have hb : (↑(n%a) : ℝ) ≤ n := by exact_mod_cast Nat.mod_le n a
  have h₁ : 0 ≤ (↑(n%a) : ℝ)*(a-(n%a : ℕ))/(2*a) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr)) (by positivity)
  have hc : -((↑(n%a) : ℝ)*mean cs a)/n ≤ correction cs a n := by
    unfold correction
    apply div_le_div_of_nonneg_right _ hn.le
    dsimp
    linarith [show (0 : ℝ) ≤ total cs (n%a) by positivity]
  have hc' : -(mean cs a / ((n : ℝ)/a)) ≤ correction cs a n := by
    rw [div_div_eq_mul_div, ← neg_div]
    exact le_trans (div_le_div_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_right hr (mean_nn cs a)]) hn.le) hc
  refine ⟨?_,?_,hc'⟩
  · have hq : n ≤ 2*(n/a)*a := by
      have hh := Nat.mul_le_mul_right a (show 1 ≤ n/a from (Nat.le_div_iff_mul_le ha0).mpr (by simpa))
      have he := Nat.div_add_mod n a
      rw [Nat.mul_comm a (n/a)] at he
      rw [Nat.mul_assoc]
      have := Nat.mod_lt n ha0
      omega
    have hu : (n : ℝ) ≤ 2*(n/a : ℕ)*a := by exact_mod_cast hq
    unfold mean
    rw [← mul_div_assoc, div_le_div_iff₀ h hn, blocks cs a n ha0]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ total cs a by positivity),
      show 0 ≤ (a:ℝ)*tri (n/a)*a by positivity,
      show 0 ≤ (↑(n/a):ℝ)*(n%a : ℕ)*a by positivity,
      show 0 ≤ (total cs (n%a):ℝ)*a by positivity]
  · have hm : -mean cs a ≤ -((↑(n%a) : ℝ)*mean cs a)/n := by
      rw [le_div_iff₀ hn]
      linarith [mul_le_mul_of_nonneg_right hb (mean_nn cs a)]
    rw [signed_step cs a n ha0 (by omega)]
    linarith

theorem ratio_cap {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    All (fun x => x ≤ 2^cs.length * (2*mean cs n+1)) cs n := by
  induction cs generalizing n with
  | nil =>
    have hn := vp v
    rw [All, mean, unit_total, List.length_nil, pow_zero, one_mul, ← mul_div_assoc,
      tri_real]
    field_simp
    linarith
  | cons a cs ih =>
    obtain ⟨hl,hu,_⟩ := step_control v
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    rw [All, List.length_cons]
    constructor
    · exact hu.trans (le_mul_of_one_le_left (by linarith [mean_nn (a::cs) n])
        (one_le_pow₀ (by norm_num)))
    · apply (ih hv).imp
      intro x hx
      rw [pow_succ, mul_assoc]
      exact hx.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Coins
