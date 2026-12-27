import CoinProof.ColumnStep
noncomputable section
namespace Coins

/-- Truncate the nested differences of the signed correction. The two
recursive arguments have the same complete lower prefix. -/
def cutJ : ℕ → List ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 0
  | _+1, [], a, L => -(a:ℝ)*((a:ℝ)-1)*P (frac a L)/2
  | h+1, d::cs, a, L =>
    -(a:ℝ)*((a:ℝ)/d-1)*P (frac a L)/2 +
      (cutJ h cs d (L%a) - frac a L * cutJ h cs d a)

/-- Uniform in every argument L, including zero and exact multiples. -/
theorem cutJ_bound (h : ℕ) {cs : List ℕ} {a : ℕ} {t D K : ℝ}
    (ht : 1 ≤ t) (v : Valid cs a) (b : All (Band t D) cs a)
    (hk : 1+2*((cs.length:ℝ)+1) ≤ K) (L : ℕ) :
    |J cs a L - cutJ h cs a L| * t^h ≤ 4^h*K*t*a := by
  have hp : 0 < t := by linarith
  have hK : 0 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) cs.length]
  induction h generalizing cs a L with
  | zero =>
    rw [cutJ,sub_zero,pow_zero,mul_one,pow_zero,one_mul]
    have hu := J_bound v (b.imp (fun _ hx => hx.2.1)) L
    apply hu.trans
    rw [mul_comm (K*t)]
    apply mul_le_mul_of_nonneg_left _ (vp v).le
    linarith only [mul_le_mul_of_nonneg_right hk hp.le,ht]
  | succ h ih =>
    cases cs with
    | nil =>
      rw [← column_eq v,column,cutJ,sub_self,abs_zero,zero_mul]
      positivity
    | cons d cs =>
      have hv := valid_up v.2.2 (Nat.sub_le d 1)
      have hd := vp hv
      have ha := vp v
      have hr := (le_div_iff₀ hd).mp b.1.1
      rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hk
      have hk' : 1+2*((cs.length:ℝ)+1) ≤ K := by linarith
      have h₁ := ih hv b.2 hk' (L%a)
      have h₂ := ih hv b.2 hk' a
      have hf := frac_mem ha L
      let x := J cs d (L%a)-cutJ h cs d (L%a)
      let y := J cs d a-cutJ h cs d a
      have he : J (d::cs) a L - cutJ (h+1) (d::cs) a L =
          x-frac a L*y := by
        unfold x y
        rw [signed_column_step v,cutJ]
        ring
      have hu : |x-frac a L*y| ≤ |x| +|y| := by
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_of_nonneg hf.1]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hf.2.le)
      rw [he,pow_succ t,← mul_assoc]
      have hh : (|x| +|y|)*t^h ≤ 4^h*K*t*d + 4^h*K*t*d := by
        rw [add_mul]
        exact add_le_add h₁ h₂
      apply (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le h)).trans hh) hp.le).trans
      rw [pow_succ (4:ℝ)]
      linarith only [mul_le_mul_of_nonneg_left hr
        (show 0 ≤ (4:ℝ)^h*K*t by positivity)]

def cutErrors (h : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => cutJ h cs a n / n + cutErrors h cs a

def cutMean (h : ℕ) (cs : List ℕ) (n : ℕ) :=
  (ratioSum cs n - (cs.length+1:ℝ))/2 + cutErrors h cs n

theorem cut_errors_bound (h : ℕ) {cs : List ℕ} {n : ℕ} {t D K : ℝ}
    (ht : 1 ≤ t) (v : Valid cs n) (b : All (Band t D) cs n)
    (hk : 1+2*(cs.length:ℝ) ≤ K) :
    |errorSum cs n - cutErrors h cs n| *t^h ≤ (cs.length:ℝ)*(2*4^h*K) := by
  induction cs generalizing n with
  | nil => simp [errorSum,cutErrors]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have hn := vp v
    have hr := (le_div_iff₀ (vp hv)).mp b.1.1
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hk ⊢
    have hK : 0 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) cs.length]
    have h₁ := cutJ_bound h ht hv b.2 hk n
    have h₂ := ih hv b.2 (by linarith)
    have hl : |correction cs a n - cutJ h cs a n/n| *t^h ≤ 2*4^h*K := by
      change |J cs a n/n - cutJ h cs a n/n| *t^h ≤ _
      rw [← sub_div,abs_div,abs_of_pos hn,div_mul_eq_mul_div,div_le_iff₀ hn]
      linarith only [h₁,mul_le_mul_of_nonneg_left hr
        (show 0 ≤ (4:ℝ)^h*K by positivity)]
    rw [errorSum,cutErrors,add_sub_add_comm]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (by linarith : 0 ≤ t) h)).trans
    rw [add_mul]
    linarith only [hl,h₂]

/-- At h=2 and h=3 this is the uniform nested remainder needed before
expanding the rational coefficients of the third and fourth objectives. -/
theorem cut_mean_bound (h : ℕ) {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (v : Valid cs n) (b : All (Band t D) cs n) :
    |mean cs n - cutMean h cs n| ≤
      (cs.length:ℝ)*(2*4^h*(1+2*(cs.length:ℝ)))/t^h := by
  rw [cutMean,signed_total cs n v,add_sub_add_left_eq_sub,
    le_div_iff₀ (pow_pos (by linarith : 0 < t) h)]
  exact cut_errors_bound h ht v b le_rfl

theorem cut_minimum_bound (h k : ℕ) {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (s : Finset (List ℕ)) (a b : List ℕ)
    (ha : a ∈ s) (hb : b ∈ s) (opt : Optimal n (k+1) a)
    (win : ∀ c ∈ s, Valid c n ∧ c.length = k ∧ All (Band t D) c n)
    (mini : ∀ c ∈ s, cutMean h b n ≤ cutMean h c n) :
    |mean a n - cutMean h b n| ≤ (k:ℝ)*(2*4^h*(1+2*(k:ℝ)))/t^h := by
  refine finite_min_error (f := fun c => mean c n) (g := fun c => cutMean h c n) ha hb ?_ mini ?_
  · intro c hc
    obtain ⟨v,l,_⟩ := win c hc
    exact div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 c v (by omega)) (vp v).le
  · intro c hc
    obtain ⟨v,l,w⟩ := win c hc
    simpa only [l] using cut_mean_bound h ht v w

end Coins
