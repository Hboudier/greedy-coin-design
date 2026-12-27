import CoinProof.Model
import CoinProof.Rough

noncomputable section
namespace Coins

theorem product_growth {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n) :
    |(n:ℝ)-t^(cs.length+1)| ≤ (2^(cs.length+1)-1)*D*t^cs.length := by
  induction cs generalizing n with
  | nil =>
    simp only [List.length_nil,zero_add,pow_one,pow_zero,mul_one]
    linarith only [show |(n:ℝ)-t| ≤ D from b.2.2]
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
    have h₁ := mul_le_mul (show x ≤ 2*t from b.1.2.1) (ih hv b.2)
      (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show |x-t| ≤ D from b.1.2.2)
      (pow_pos ht (cs.length+1)).le
    apply (add_le_add h₁ h₂).trans
    rw [pow_succ (2:ℝ) (cs.length+1),pow_succ t cs.length]
    exact le_of_eq (by ring)

/-- Descending list index i corresponds to paper denomination k-i. -/
theorem coin_growth {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n)
    (i j : ℕ) (h : i+j+1 = cs.length) :
    |((cs[i]'(by omega)):ℝ)-t^(j+1)| ≤ (2^(j+1)-1)*D*t^j := by
  induction cs generalizing n i with
  | nil => simp at h
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      have e : j = cs.length := by omega
      subst j
      exact product_growth ht hd hv b.2
    | succ i =>
      exact ih hv b.2 i (by omega)

theorem initial_band {cs : List ℕ} {n : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (v : Valid cs n) (root : t^(cs.length+1) = n)
    (costBound : mean cs n ≤ (cs.length+1 : ℝ)*t/2)
    (big : 4*firstK cs.length ≤ t) :
    All (Band t (spread t cs n)) cs n := by
  have h := (first_localization ht v root costBound).2.2
  have he : spread t cs n ≤ t/2 := by
    nlinarith [mul_le_mul_of_nonneg_right big (show 0 ≤ t by linarith)]
  apply (spread_le.mp (le_refl (spread t cs n))).imp
  intro x hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact ⟨by linarith, by linarith, hx⟩

end Coins
