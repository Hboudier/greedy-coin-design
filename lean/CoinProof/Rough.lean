import CoinProof.Control

noncomputable section
namespace Coins

theorem product_cap {cs : List ℕ} {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (v : Valid cs n) (cap : All (fun x => x ≤ b) cs n) :
    (n : ℝ) ≤ b^(cs.length+1) ∧ All (fun x => (n : ℝ) ≤ x*b^cs.length) cs n := by
  induction cs generalizing n with
  | nil =>
    rw [List.length_nil,zero_add,pow_one,All,pow_zero,mul_one]
    exact ⟨cap,le_rfl⟩
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    obtain ⟨h₁,h₂⟩ := ih hv cap.2
    have hu := (div_le_iff₀ ha).mp cap.1
    rw [List.length_cons,All]
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ b (cs.length+1), mul_comm]
      exact hu.trans (mul_le_mul_of_nonneg_left h₁ hb)
    · calc
        _ = ((n:ℝ)/a)*a := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
    · apply h₂.imp
      intro x hx
      rw [pow_succ]
      linarith only [hu,mul_le_mul_of_nonneg_left hx hb]

theorem lower_ratios {cs : List ℕ} {n : ℕ} {B t : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (v : Valid cs n) (root : t^(cs.length+1) = n)
    (cap : All (fun x => x ≤ B*t) cs n) :
    All (fun x => t ≤ B^cs.length*x) cs n := by
  apply (product_cap (mul_nonneg hB ht.le) v cap).2.imp
  intro x hx
  rw [← root, pow_succ, mul_pow] at hx
  apply le_of_mul_le_mul_left _ (pow_pos ht cs.length)
  linarith only [hx]

theorem rough_error {cs : List ℕ} {n : ℕ} {t C : ℝ} (ht : 0 < t)
    (hc : 0 ≤ C) (v : Valid cs n) (lo : All (fun x => t ≤ C*x) cs n) :
    -(2^(cs.length+1)-2)*mean cs n*C ≤ errorSum cs n*t := by
  induction cs generalizing n with
  | nil => simp [errorSum]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have hp := div_pos (vp v) (vp hv)
    obtain ⟨hl,_,he⟩ := step_control v
    have hu : mean cs a/((n:ℝ)/a)*t ≤ mean cs a*C := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left lo.1 (mean_nn cs a)]
    have hk : 0 ≤ (2:ℝ)^(cs.length+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [errorSum, List.length_cons,pow_succ _ (cs.length+1)]
    linarith only [ih hv lo.2,hu,mul_le_mul_of_nonneg_right he ht.le,
      mul_le_mul_of_nonneg_right hl (mul_nonneg hk hc)]

def capK (m : ℕ) : ℝ := 2^m*((m:ℝ)+2)
def roughK (m : ℕ) : ℝ := (m+1 : ℝ) * (1 + 2^(m+1)*(capK m)^m)
def firstK (m : ℕ) : ℝ := 2*(capK m + 1)*roughK m

theorem first_localization {cs : List ℕ} {n : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (v : Valid cs n) (root : t^(cs.length+1) = n)
    (costBound : mean cs n ≤ (cs.length+1 : ℝ)*t/2) :
    0 ≤ energy t cs n ∧ energy t cs n ≤ roughK cs.length ∧
    spread t cs n ^ 2 ≤ firstK cs.length*t := by
  have ht' : 0 < t := by linarith
  have hb : 0 ≤ capK cs.length := by unfold capK; positivity
  have cap : All (fun x => x ≤ capK cs.length*t) cs n := by
    apply (ratio_cap v).imp
    intro x hx
    unfold capK
    rw [mul_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨hg,hs⟩ := energy_bounds ht' hb v cap
  have hl := lower_ratios ht' hb v root cap
  have hC := pow_nonneg hb cs.length
  have e := rough_error ht' hC v hl
  have he : -(2^(cs.length+1) : ℝ)*((cs.length+1:ℝ)/2)*(capK cs.length)^cs.length ≤ errorSum cs n := by
    apply le_of_mul_le_mul_right _ ht'
    linarith only [e,mul_le_mul_of_nonneg_right costBound
      (mul_nonneg (show (0:ℝ) ≤ 2^(cs.length+1) by positivity) hC),
      mul_nonneg (mean_nn cs n) hC]
  have hu : energy t cs n ≤ roughK cs.length := by
    rw [root_energy ht' v root]
    unfold roughK
    linarith only [signed_total cs n v,he,costBound]
  refine ⟨hg,hu,hs.trans ?_⟩
  unfold firstK
  rw [mul_right_comm _ (roughK cs.length)]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Coins
