import CoinProof.Growth

noncomputable section
namespace Coins

theorem round_step {t θ : ℝ} (ht : 8 ≤ t) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    {a : ℕ} (ha : t/2 ≤ a) :
    ∃ b : ℕ, a < b ∧ t/2 ≤ b ∧ Band t 2 ((b:ℝ)/a) ∧ |frac a b-θ| * t ≤ 2 := by
  let q := ⌊t⌋₊
  let r := ⌊(a:ℝ)*θ⌋₊
  have hp : (0:ℝ) < a := by linarith
  have hq : (q:ℝ) ≤ t := Nat.floor_le (by linarith)
  have hq' : t < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : (r:ℝ) ≤ (a:ℝ)*θ := Nat.floor_le (by positivity)
  have hr' : (a:ℝ)*θ < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : (r:ℝ) < a := hr.trans_lt (by nlinarith)
  have he : r < a := by exact_mod_cast hl
  have hh : (2:ℕ) ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith)
  have hab : a < r+a*q := by have := Nat.mul_le_mul_left a hh; omega
  have hfrac : frac a (r+a*q) = (r:ℝ)/a := by
    rw [frac,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]
  have hx : (↑(r+a*q):ℝ)/a = q+(r:ℝ)/a := by push_cast; field_simp; ring
  have h₁ : (r:ℝ)/a ≤ θ := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : (r:ℝ)/a < 1 := (div_lt_one hp).mpr hl
  have h₃ : 0 ≤ (r:ℝ)/a := by positivity
  refine ⟨r+a*q,hab,ha.trans (by exact_mod_cast hab.le : (a:ℝ) ≤ ↑(r+a*q)),?_⟩
  rw [hfrac,hx]
  refine ⟨⟨by linarith, by linarith, abs_le.mpr ⟨by linarith,by linarith⟩⟩,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  have he' : (r:ℝ)/a*a = r := by field_simp
  nlinarith only [he',hr',mul_le_mul_of_nonneg_left (show t ≤ 2*a by linarith)
    (sub_nonneg.mpr h₁)]

def Near (θ t : ℝ) : List ℕ → ℕ → Prop
  | [], _ => True
  | a::cs, n => |frac a n-θ| * t ≤ 2 ∧ Near θ t cs a

theorem rounded_prefix {t θ : ℝ} (ht : 8 ≤ t) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (j : ℕ) :
    ∃ (cs : List ℕ) (a : ℕ), cs.length = j ∧ Valid cs (a-1) ∧
      t/2 ≤ a ∧ All (Band t 2) cs a ∧ Near θ t cs a := by
  induction j with
  | zero =>
    have hu : (⌊t⌋₊:ℝ) ≤ t := Nat.floor_le (by linarith)
    have hl := Nat.lt_floor_add_one t
    have hh : 2 ≤ ⌊t⌋₊ := by exact_mod_cast (show (2:ℝ) ≤ ⌊t⌋₊ by linarith)
    exact ⟨[],⌊t⌋₊,rfl,by rw [Valid]; omega,by linarith,
      ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩,trivial⟩
  | succ j ih =>
    obtain ⟨cs,a,hlen,hv,ha,hb,hc⟩ := ih
    obtain ⟨b,hab,hl,hx,he⟩ := round_step ht hθ hθ' ha
    have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
    exact ⟨a::cs,b, by simp [hlen],⟨ha',by omega,hv⟩,hl,⟨hx,hb⟩,⟨he,hc⟩⟩

def radius (j : ℕ) : ℝ := 4*2^(j+1)

theorem finish_prefix {cs : List ℕ} {a n : ℕ} {t : ℝ}
    (ht : 8 ≤ t) (v : Valid cs (a-1)) (b : All (Band t 2) cs a)
    (root : t^(cs.length+1+1) = n) (big : 2*radius cs.length ≤ t) :
    Valid (a::cs) n ∧ All (Band t (radius cs.length)) (a::cs) n := by
  let j := cs.length
  have hp : 0 < t := by linarith
  have hv := valid_up v (Nat.sub_le a 1)
  have ha := vp hv
  have h := product_growth hp (by norm_num : (0:ℝ) ≤ 2) hv b
  have e : |(a:ℝ)-t^(j+1)| ≤ radius j/2*t^j := by
    refine le_trans h (mul_le_mul_of_nonneg_right ?_ (pow_pos hp _).le)
    unfold radius j
    linarith
  have hh : t^(j+1) ≤ 2*(a:ℝ) := by
    have hg : radius j ≤ t := by change 2*radius j ≤ t at big; linarith
    have hl := (abs_le.mp e).1
    rw [pow_succ]
    rw [pow_succ] at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hg (pow_pos hp j).le]
  have hr : 2 ≤ radius j := by
    unfold radius
    linarith [show (1:ℝ) ≤ 2^(j+1) by exact one_le_pow₀ (by norm_num)]
  have he : |(n:ℝ)/a-t| ≤ radius j := by
    rw [show (n:ℝ)/a-t=((n:ℝ)-t*a)/a by field_simp,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    have hn : (n:ℝ)-t*a = -(t*((a:ℝ)-t^(j+1))) := by
      rw [← root, pow_succ t (cs.length+1)]
      unfold j
      ring
    rw [hn,abs_neg,abs_mul,abs_of_pos hp]
    have h₁ := mul_le_mul_of_nonneg_left e hp.le
    have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ radius j by linarith)
    rw [pow_succ] at h₂
    linarith only [h₁,h₂]
  change 2*radius j ≤ t at big
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hna : (1:ℝ) ≤ (n:ℝ)/a := by linarith
  rw [le_div_iff₀ ha,one_mul] at hna
  have hv' := vp v
  have ha' : 0 < a-1 := by exact_mod_cast hv'
  exact ⟨⟨by omega,by exact_mod_cast hna,v⟩,⟨by linarith, by linarith, he⟩,
    b.imp fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans hr⟩⟩

end Coins
