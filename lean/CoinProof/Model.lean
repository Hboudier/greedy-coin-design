import CoinProof.Nested

noncomputable section
namespace Coins

def Band (t D x : ℝ) := t/2 ≤ x ∧ x ≤ 2*t ∧ |x-t| ≤ D

def frac (a n : ℕ) : ℝ := (↑(n%a) : ℝ)/a
def P (x : ℝ) : ℝ := x*(1-x)

theorem frac_mem {a : ℕ} (ha : 0 < (a:ℝ)) (n : ℕ) :
    0 ≤ frac a n ∧ frac a n < 1 := by
  unfold frac
  exact ⟨by positivity, (div_lt_one ha).mpr (by exact_mod_cast Nat.mod_lt n (show 0 < a by exact_mod_cast ha))⟩

theorem frac_eq {a : ℕ} (ha : 0 < (a:ℝ)) (n : ℕ) :
    (n:ℝ)/a = (n/a : ℕ) + frac a n := by
  unfold frac
  field_simp
  have he : (n : ℝ) = (a:ℝ)*(n/a : ℕ)+(n%a : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n a).symm
  linarith

theorem model {cs : List ℕ} {a : ℕ} {t D : ℝ} (v : Valid cs a) (b : All (Band t D) cs a) :
    ∃ (d μ : ℝ) (R : ℕ → ℝ), 0 < d ∧ Band t D (a/d) ∧
      (∀ L : ℕ, (total cs L:ℝ) = (L:ℝ)^2/(2*d)-L/2+L*μ+R L) ∧
      ∀ L, |R L| ≤ (a:ℝ)*(6*(cs.length+1:ℝ)) := by
  cases cs with
  | nil =>
    refine ⟨1,0,fun _ => 0,one_pos,by rw [div_one]; exact b,?_,?_⟩
    · intro L
      rw [unit_total]
      linarith [tri_real L]
    · intro L
      simp
  | cons d cs =>
    have hv := valid_up v.2.2 (Nat.sub_le d 1)
    have hd := vp hv
    refine ⟨d, mean cs d, J cs d, hd, b.1, fun L => nested_prefix cs d L
      (by exact_mod_cast hd),?_⟩
    intro L
    have hu := J_bound hv (b.2.imp (fun x hx => hx.2.1 : ∀ x, Band t D x → x ≤ 2*t)) L
    have hh := (le_div_iff₀ hd).mp b.1.1
    have h₁ : (d:ℝ)*t ≤ 2*a := by linarith
    have h₂ : (d:ℝ) ≤ a := by exact_mod_cast v.2.1
    rw [List.length_cons]
    push_cast
    linarith only [hu,h₂, h₁, mul_le_mul_of_nonneg_right h₁
      (show (0:ℝ) ≤ cs.length by positivity),show (0:ℝ) ≤ a by positivity,
      show (0:ℝ) ≤ (a:ℝ)*cs.length by positivity]

theorem layer_eq {cs : List ℕ} {a n : ℕ} {d μ : ℝ} {R : ℕ → ℝ}
    (ha : 0 < (a:ℝ)) (hn : 0 < (n:ℝ)) (hd : 0 < d)
    (e : ∀ L : ℕ, (total cs L:ℝ) = (L:ℝ)^2/(2*d)-L/2+L*μ+R L) :
    (correction cs a n + P (frac a n)/2)*((n:ℝ)/a) =
      ((n:ℝ)/a - (a:ℝ)/d + 1)*P (frac a n)/2 +
      (R (n%a) - frac a n * R a)/a := by
  unfold correction mean P frac
  dsimp only
  rw [e (n%a),e a]
  field_simp
  ring

theorem layer_bound {cs : List ℕ} {a n : ℕ} {t D : ℝ} (v : Valid (a::cs) n) (b : All (Band t D) (a::cs) n) :
    |correction cs a n + P (frac a n)/2| * t ≤ 2*D+1+24*(cs.length+1:ℝ) := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  have ha := vp hv
  obtain ⟨d,μ,R,hd,hb,he,hr⟩ := model hv b.2
  obtain ⟨hf,hf'⟩ := frac_mem ha n
  have hp : |P (frac a n)| ≤ 1 := by
    rw [P,abs_of_nonneg (mul_nonneg hf (by linarith))]
    nlinarith
  have h₁ : |(n:ℝ)/a-a/d+1| ≤ 2*D+1 := by
    have hx := abs_le.mp b.1.2.2
    have hy := abs_le.mp hb.2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |(R (n%a) - frac a n * R a)/a| ≤ 12*(cs.length+1:ℝ) := by
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hf]
    linarith only [hr (n%a), hr a, mul_le_mul_of_nonneg_right hf'.le (abs_nonneg (R a))]
  have h₃ := congrArg abs (layer_eq (n:=n) ha (vp v) hd he)
  rw [abs_mul,abs_of_pos (div_pos (vp v) ha)] at h₃
  have h₄ := le_trans (le_of_eq h₃) (abs_add_le _ _)
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₄
  have h₅ := mul_le_mul_of_nonneg_left b.1.1 (abs_nonneg (correction cs a n + P (frac a n)/2))
  linarith only [h₁,h₂,h₄,h₅,mul_le_mul_of_nonneg_left hp
    (abs_nonneg ((n:ℝ)/a-a/d+1))]

end Coins
