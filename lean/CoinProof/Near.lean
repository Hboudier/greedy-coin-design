import CoinProof.Approx
import CoinProof.Construct

noncomputable section
namespace Coins

theorem periodic_lower {x θ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 1) (z : ℤ) :
    P θ - P x ≤ |x-θ+z| := by
  unfold P
  have hp := mul_nonneg hx (sub_nonneg.mpr hx')
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have hh : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    apply le_trans _ (neg_le_abs _)
    nlinarith [sq_nonneg θ]
  · subst z
    rw [Int.cast_zero,add_zero]
    rcases le_total x θ with h|h
    · apply le_trans _ (neg_le_abs _)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hθ)]
    · apply le_trans _ (le_abs_self _)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-x-θ by linarith)]
  · have hh : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    apply le_trans _ (le_abs_self _)
    nlinarith [sq_nonneg (1-θ)]

theorem near_sums {cs : List ℕ} {a : ℕ} {θ t : ℝ}
    (ht : 0 < t) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (v : Valid cs a)
    (near : Near θ t cs a) :
    |mass cs a - (cs.length:ℝ)*θ| ≤ 2*cs.length/t ∧
    (cs.length:ℝ)*P θ - phaseSum cs a ≤ 2*cs.length/t := by
  induction cs generalizing a with
  | nil => simp [phaseSum,mass]
  | cons d cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le d 1)
    obtain ⟨hl,hu⟩ := ih hv near.2
    have h₁ := (le_div_iff₀ ht).mpr near.1
    have hf := frac_mem (vp hv) a
    have h₂ := periodic_lower hf.1 hf.2.le hθ hθ' 0
    rw [Int.cast_zero,add_zero] at h₂
    rw [mass_cons,phase_cons,List.length_cons]
    push_cast
    rw [show 2*((cs.length:ℝ)+1)/t = 2*cs.length/t + 2/t by ring]
    obtain ⟨ha,hb⟩ := abs_le.mp h₁
    obtain ⟨hc,hd⟩ := abs_le.mp hl
    constructor
    · rw [abs_le]
      constructor <;> linarith
    · linarith

theorem energy_upper {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 0 < t) (v : Valid cs n) (b : All (Band t D) cs n) :
    energy t cs n ≤ (cs.length+1 : ℝ)*(2*D^2/t) := by
  have step (x : ℝ) (hb : Band t D x) : gap t x ≤ 2*D^2/t := by
    have hp : 0 < x := by linarith [hb.1]
    apply (gap_bounds ht hp).2.2.trans
    rw [div_le_div_iff₀ hp ht]
    have h := pow_le_pow_left₀ (abs_nonneg _) hb.2.2 2
    rw [sq_abs] at h
    linarith only [mul_le_mul_of_nonneg_right h ht.le,
      mul_le_mul_of_nonneg_right hb.1 (sq_nonneg D)]
  induction cs generalizing n with
  | nil => rw [energy,List.length_nil,Nat.cast_zero,zero_add,one_mul]; exact step n b
  | cons a cs ih =>
    rw [energy,List.length_cons]
    push_cast
    linarith only [step _ b.1, ih (valid_up v.2.2 (Nat.sub_le a 1)) b.2]



theorem choose_phase {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∃ z : ℤ, (m+1 : ℝ)*t = m*θ+z) ∧
      target m t (center m t) = ((m+1:ℝ)*t-(m+1:ℝ))/2-m*P θ/2 := by
  let δ := center m t
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h : (0:ℝ) < m := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp (center_bound m t)
  change -(1/2) ≤ δ at hl
  change δ ≤ 1/2 at hu
  have h₁ : -(1/2) ≤ δ/m := (le_div_iff₀ h).mpr (by linarith)
  have h₂ : δ/m < 1/2 := (div_lt_iff₀ h).mpr (by linarith)
  refine ⟨1/2+δ/m,by linarith,by linarith,?_,?_⟩
  · refine ⟨round ((m+1:ℝ)*t-(m:ℝ)/2),?_⟩
    rw [mul_add,show (m:ℝ)*(δ/m)=δ by field_simp]
    unfold δ center
    dsimp only
    ring
  · unfold target P
    unfold δ
    field_simp
    ring

theorem matched_phase {cs : List ℕ} {a n : ℕ} {θ t : ℝ}
    (ht : 0 < t) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (v : Valid (a::cs) n)
    (root : t^((a::cs).length+1) = n)
    (near : Near θ t cs a) (coset : ∃ z : ℤ, ((a::cs).length+1:ℝ)*t =
      (a::cs).length*θ+z) :
    ((a::cs).length:ℝ)*P θ - phaseSum (a::cs) n ≤
      energy t (a::cs) n + 4*cs.length/t := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  obtain ⟨hm,hp⟩ := near_sums ht hθ hθ' hv near
  obtain ⟨i,hi⟩ := mass_int v
  obtain ⟨z,hz⟩ := coset
  have hf := frac_mem (vp hv) n
  have he := periodic_lower hf.1 hf.2.le hθ hθ' (i-z)
  have hg : 0 ≤ energy t (a::cs) n := by
    have hc := ratio_cap v
    let B := 2^(a::cs).length*(2*mean (a::cs) n+1)
    have hB : 0 ≤ B := by have := mean_nn (a::cs) n; unfold B; positivity
    apply (energy_bounds ht (div_nonneg hB ht.le) v ?_).1
    rw [div_mul_cancel₀ _ ht.ne']
    exact hc
  have hx : frac a n - θ + (↑(i-z):ℝ) =
      energy t (a::cs) n - (mass cs a - (cs.length:ℝ)*θ) := by
    rw [root_energy ht v root,hi,mass_cons,hz,List.length_cons]
    push_cast
    ring
  rw [hx] at he
  have h₁ := abs_sub (energy t (a::cs) n) (mass cs a - (cs.length:ℝ)*θ)
  rw [abs_of_nonneg hg] at h₁
  rw [phase_cons]
  have hl : ((a::cs).length:ℝ) = cs.length+1 := by simp
  rw [hl]
  linarith only [hm,hp,he,h₁,show 4*(cs.length:ℝ)/t = 2*(2*cs.length/t) by ring]

end Coins
