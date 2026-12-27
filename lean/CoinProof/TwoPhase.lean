import CoinProof.Minima

noncomputable section
namespace Coins

/-- The paper's periodic P, obtained by applying the quadratic to a fractional part. -/
def periodicP (x : ℝ) : ℝ := P (Int.fract x)

def H (x : ℝ) : ℝ := x-periodicP x

theorem periodicP_mem (x : ℝ) : 0 ≤ periodicP x ∧ periodicP x ≤ 1/4 := by
  have ha := Int.fract_nonneg x
  have hb := Int.fract_lt_one x
  unfold periodicP P
  exact ⟨mul_nonneg ha (by linarith),by nlinarith only [sq_nonneg (Int.fract x-1/2)]⟩

theorem periodicP_abs_sub (x y : ℝ) : |periodicP x-periodicP y| ≤ |x-y| := by
  have step (a b : ℝ) : periodicP b-periodicP a ≤ |a-b| := by
    have h := periodic_lower (Int.fract_nonneg a) (Int.fract_lt_one a).le
      (Int.fract_nonneg b) (Int.fract_lt_one b).le (⌊a⌋-⌊b⌋)
    convert h using 2
    rw [Int.cast_sub,Int.fract,Int.fract]
    ring
  exact abs_le.mpr ⟨by linarith only [step x y],by simpa [abs_sub_comm] using step y x⟩

theorem H_abs_sub (x y : ℝ) : |H x-H y| ≤ 2*|x-y| := by
  unfold H
  rw [show x-periodicP x - (y-periodicP y) = (x-y)-(periodicP x-periodicP y) by ring]
  linarith only [abs_sub (x-y) (periodicP x-periodicP y),periodicP_abs_sub x y]

theorem frac_periodic {a : ℕ} (aPos : (0:ℝ) < a) (n : ℕ) :
    Int.fract ((n:ℝ)/a) = frac a n := by
  rw [frac_eq aPos, add_comm,Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr (frac_mem aPos n)

theorem two_phase {n a : ℕ} (ha : (0:ℝ) < a) :
    periodicP ((a:ℝ)+(n:ℝ)/a) = P (frac a n) := by
  unfold periodicP
  rw [add_comm,Int.fract_add_natCast,frac_periodic ha]

def F₀ (t : ℝ) : ℝ := H (2*t)/2-1

theorem G_near {a n : ℕ} {t : ℝ} (ht : 4 ≤ t) (root : t^2 = n)
    (hd : |(a:ℝ)-t| ≤ 2) : |G a n t-F₀ t| ≤ 9/t := by
  let δ := (a:ℝ)-t
  let u := (a:ℝ)+(n:ℝ)/a
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have ht0 : 0 < t := by linarith
  have ha : (0:ℝ) < a := by linarith
  have hu₁ : u-2*t = δ^2/a := by
    dsimp [u,δ]
    rw [← root]
    field_simp
    <;> ring
  have hu₂ : |u-2*t| ≤ 8/t := by
    rw [hu₁,abs_of_nonneg (by positivity : 0 ≤ δ^2/(a:ℝ)),div_le_div_iff₀ ha ht0]
    have hδ : δ^2 ≤ 4 := by
      change ((a:ℝ)-t)^2 ≤ _
      nlinarith only [mul_nonneg (show 0 ≤ 2-((a:ℝ)-t) by linarith) (show 0 ≤ 2+((a:ℝ)-t) by linarith)]
    linarith only [mul_le_mul_of_nonneg_right hδ ht0.le, hl, ht]
  have hP : |P (frac a n)| ≤ 1/4 := by
    rw [← two_phase (n:=n) ha,abs_of_nonneg (periodicP_mem u).1]
    exact (periodicP_mem u).2
  have hcoeff : |1-2*δ| ≤ 5 := by
    change |1-2*((a:ℝ)-t)| ≤ 5
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : |(H u-H (2*t))/2| ≤ 8/t := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [H_abs_sub u (2*t),hu₂]
  have h₂ : |(1-2*δ)*P (frac a n)/(2*t)| ≤ 1/t := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*t),div_le_div_iff₀ (by positivity) ht0,abs_mul]
    have h := mul_le_mul hcoeff hP (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
    nlinarith only [mul_le_mul_of_nonneg_right h ht0.le,ht0]
  have hG : G a n t-F₀ t = (H u-H (2*t))/2+(1-2*δ)*P (frac a n)/(2*t) := by
    unfold G F₀ H
    dsimp only [u,δ]
    rw [two_phase ha]
    ring
  rw [hG]
  calc
    _ ≤ 8/t+1/t := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

theorem two_refined_minimum {n a : ℕ} {t : ℝ} (ht : 4 ≤ t) (root : t^2 = n)
    (opt : Optimal n 2 [a]) :
    ∃ b ∈ twoSet n t,
      (∀ c ∈ twoSet n t, G b n t-F₀ t ≤ G c n t-F₀ t) ∧
      |G b n t-F₀ t| ≤ 9/t ∧
      |mean [a] n-(F₀ t+(G b n t-F₀ t))| ≤ 3/(4*n) := by
  obtain ⟨b,hb,hG,herr⟩ := two_minimum (by linarith) root opt
  exact ⟨b,hb,fun c hc => sub_le_sub_right (hG c hc) _,G_near ht root (mem_twoSet.mp hb).2.2,
    by simpa only [add_sub_cancel] using herr⟩


/-- The order t⁻³ argument replacement stated after the two-coin expansion. -/
theorem two_argument_remainder {a n : ℕ} {t : ℝ} (ht : 4 ≤ t) (root : t^2 = n)
    (hd : |(a:ℝ)-t| ≤ 2) :
    let δ := (a:ℝ)-t
    let u := (a:ℝ)+(n:ℝ)/a
    |u-(2*t+δ^2/t-δ^3/t^2)| ≤ 32/t^3 := by
  dsimp only
  let δ := (a:ℝ)-t
  have ht0 : 0 < t := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have ha : (0:ℝ) < a := by linarith
  change |(a:ℝ)+(n:ℝ)/a-(2*t+δ^2/t-δ^3/t^2)| ≤ 32/t^3
  have he : (a:ℝ)+(n:ℝ)/a-(2*t+δ^2/t-δ^3/t^2) = δ^4/(t^2*a) := by
    rw [← root]
    unfold δ
    field_simp
    <;> ring
  rw [he,abs_of_nonneg (by positivity : 0 ≤ δ^4/(t^2*(a:ℝ)))]
  have hpow := pow_le_pow_left₀ (abs_nonneg δ) hd 4
  have hδ : δ^4 ≤ 16 := by
    calc
      δ^4 = (δ^2)^2 := by ring
      _ = (|δ|^2)^2 := by rw [sq_abs]
      _ = |δ|^4 := by ring
      _ ≤ 16 := by norm_num at hpow ⊢; exact hpow
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : t ≤ 2*(a:ℝ) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hδ (show 0 ≤ t^3 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*t^2 by positivity)]

/-- The exact two-coin expression as a function of its phase argument. -/
def twoScore (a n : ℕ) (u : ℝ) : ℝ :=
  u/2-1-(a:ℝ)*(a-1)/(2*n)*periodicP u

theorem twoScore_exact {a n : ℕ} (ha : (0:ℝ) < a) (hn : (0:ℝ) < n) :
    mean [a] n = twoScore a n ((a:ℝ)+(n:ℝ)/a) := by
  rw [two_exact ha hn, twoScore,two_phase ha]
  ring

def twoTruncated (a n : ℕ) (t : ℝ) : ℝ :=
  let δ := (a:ℝ)-t
  twoScore a n (2*t+δ^2/t-δ^3/t^2)

theorem two_truncated_uniform {a n : ℕ} {t : ℝ} (ht : 4 ≤ t) (root : t^2 = n)
    (hd : |(a:ℝ)-t| ≤ 2) :
    |mean [a] n-twoTruncated a n t| ≤ 96/t^3 := by
  let δ := (a:ℝ)-t
  let u := (a:ℝ)+(n:ℝ)/a
  let v := 2*t+δ^2/t-δ^3/t^2
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have ha : (0:ℝ) < a := by linarith
  have ha' : 1 ≤ (a:ℝ) := by linarith
  have hn : (0:ℝ) < n := by rw [← root]; exact sq_pos_of_pos (by linarith)
  have hc : |(a:ℝ)*(a-1)/(2*n)| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha')) (by positivity)),
      div_le_iff₀ (by positivity),← root]
    have H := mul_le_mul (show (a:ℝ) ≤ 2*t by linarith)
      (show (a:ℝ)-1 ≤ 2*t by linarith) (sub_nonneg.mpr ha') (by linarith : 0 ≤ 2*t)
    linarith only [H]
  have hArg : |u-v| ≤ 32/t^3 := two_argument_remainder ht root hd
  rw [twoScore_exact ha hn]
  change |twoScore a n u-twoScore a n v| ≤ _
  rw [show twoScore a n u-twoScore a n v =
    (u-v)/2-(a:ℝ)*(a-1)/(2*n)*(periodicP u-periodicP v) by unfold twoScore; ring]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
  have h := mul_le_mul hc (periodicP_abs_sub u v) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ (5/2)*|u-v| := by linarith only [h]
    _ ≤ (5/2)*(32/t^3) := mul_le_mul_of_nonneg_left hArg (by norm_num)
    _ = 80/t^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem two_truncated_minimum {n a : ℕ} {t : ℝ} (ht : 4 ≤ t) (root : t^2 = n)
    (opt : Optimal n 2 [a]) :
    ∃ b ∈ twoSet n t, (∀ c ∈ twoSet n t, twoTruncated b n t ≤ twoTruncated c n t) ∧
      |mean [a] n-twoTruncated b n t| ≤ 96/t^3 := by
  have ha := twoSet_optimal (by linarith) root opt
  obtain ⟨b,hb,hbmin⟩ := Finset.exists_min_image (twoSet n t) (fun c => twoTruncated c n t) ⟨a,ha⟩
  refine ⟨b,hb,hbmin,finite_min_error (f:=fun c => mean [c] n)
    (g:=fun c => twoTruncated c n t) (E:=96/t^3) ha hb ?_ hbmin ?_⟩
  · intro c hc
    obtain ⟨h₁,h₂,_⟩ := mem_twoSet.mp hc
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast opt.2.2 [c] ⟨h₁,h₂,by change 1 ≤ c-1; omega⟩ rfl)
      (by positivity)
  · intro c hc
    exact two_truncated_uniform ht root (mem_twoSet.mp hc).2.2

end Coins
