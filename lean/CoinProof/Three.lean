import CoinProof.Minima
import CoinProof.Expansion

noncomputable section
namespace Coins

/-- The order t⁻¹ approximation with the three fractional phases kept exact. -/
def tripleApprox (t a u v p q r : ℝ) : ℝ :=
  let x := a-t
  let y := u-t
  let z := v-t
  3*t/2-3/2-(p+q)/2 +
    ((x^2+y^2+z^2)/4-(x-y-1)*p/2-(y-z-1)*q/2-r/2)/t

def tripleError (D : ℝ) : ℝ :=
  (3*D*(3*D^2+D^3))/4 + D^3/2 +
    2*D*(2*D+1) + (2*D+1+D*(D+1))/2

private theorem abs_product {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem ratio_remainder {t D x y : ℝ} (ht : 0 < t)
    (hy : t/2 ≤ t+y) (hxD : |x| ≤ D) (hyD : |y| ≤ D) :
    |(t+x-1)/(t+y) - (1+(x-y-1)/t)| * t^2 ≤ 2*D*(2*D+1) := by
  have hp : 0 < t+y := by linarith
  have hxy : |x-y-1| ≤ 2*D+1 := by
    have H := abs_sub (x-y) (1:ℝ)
    rw [abs_one] at H
    linarith only [H, abs_sub x y, hxD, hyD]
  have hid : (t+x-1)/(t+y) - (1+(x-y-1)/t) = -(y*(x-y-1))/(t*(t+y)) := by
    field_simp
    <;> ring
  rw [hid, abs_div, abs_of_pos (mul_pos ht hp), abs_neg]
  have h := abs_product hyD hxy
  apply (mul_le_mul_right (mul_pos ht hp)).mp
  calc
    |y*(x-y-1)|/(t*(t+y))*t^2 * (t*(t+y))
        = |y*(x-y-1)| *t^2 := by field_simp
    _ ≤ (D*(2*D+1))*t^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ (2*D*(2*D+1))*(t*(t+y)) := by
      have hd := (abs_nonneg _).trans hyD
      nlinarith only [mul_le_mul_of_nonneg_left hy
        (show 0 ≤ 2*D*(2*D+1)*t by positivity)]

/-- A bound for the full three-coin approximation, uniform over the stated band.
The last coefficient multiplies the nested phase difference. -/
theorem triple_uniform_algebra {t D a u v p q r : ℝ} (ht : 1 ≤ t)
    (prod : a*u*v = t^3) (hu : t/2 ≤ u) (hv : t/2 ≤ v)
    (haD : |a-t| ≤ D) (huD : |u-t| ≤ D) (hvD : |v-t| ≤ D)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1) :
    |triple a u v p q r - tripleApprox t a u v p q r| ≤ tripleError D/t^2 := by
  let x := a-t
  let y := u-t
  let z := v-t
  let S := x+y+z
  let B := x*y+x*z+y*z
  let C := x*y*z
  let A := 3*D^2+D^3
  have ht0 : 0 < t := by linarith
  have hd : 0 ≤ D := (abs_nonneg _).trans haD
  have hy : 0 < u := by linarith
  have hz : 0 < v := by linarith
  have hxD : |x| ≤ D := haD
  have hyD : |y| ≤ D := huD
  have hzD : |z| ≤ D := hvD
  have hB : |B| ≤ 3*D^2 := by
    unfold B
    linarith only [abs_add_le (x*y+x*z) (y*z), abs_add_le (x*y) (x*z),
      abs_product hxD hyD, abs_product hxD hzD, abs_product hyD hzD]
  have hC : |C| ≤ D^3 := by
    unfold C
    simpa [pow_succ] using abs_product (abs_product hxD hyD) hzD
  have hS0 : |S| ≤ 3*D := by
    unfold S
    linarith only [abs_add_le (x+y) z, abs_add_le x y, hxD, hyD, hzD]
  have hroot : t^2*S+t*B+C=0 := by
    unfold S B C x y z
    linarith only [prod]
  have hS : |S| *t ≤ A := by
    have he : S*t = -B-C/t := by field_simp; linarith only [hroot]
    have hc : |C|/t ≤ D^3 := by
      rw [div_le_iff₀ ht0]
      exact hC.trans (by simpa using mul_le_mul_of_nonneg_left ht (show 0 ≤ D^3 by positivity))
    calc
      |S| *t = |-B-C/t| := by rw [← he,abs_mul,abs_of_pos ht0]
      _ ≤ |B|+|C|/t := by simpa [abs_div,abs_of_pos ht0] using abs_sub (-B) (C/t)
      _ ≤ A := by unfold A; linarith only [hB,hc]
  have hSq : S^2*t ≤ 3*D*A := by
    have h := mul_le_mul hS0 hS (by positivity) (by positivity : 0 ≤ 3*D)
    rwa [← mul_assoc, ← pow_two, sq_abs] at h
  have hlead : |S/2-(x^2+y^2+z^2)/(4*t)| *t^2 ≤ 3*D*A/4+D^3/2 := by
    have he : (S/2-(x^2+y^2+z^2)/(4*t))*t^2 = -(S^2*t/4+C/2) := by
      field_simp
      have hb : 2*B=S^2-(x^2+y^2+z^2) := by unfold B S; ring
      nlinarith only [hroot,congrArg (fun w : ℝ => w*t) hb]
    rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,he,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ S^2*t/4),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hSq,hC]
  let e₁ := (a-1)/u - (1+(x-y-1)/t)
  let e₂ := (u-1)/v - (1+(y-z-1)/t)
  let e₃ := a*(a-1)/t^3-1/t
  have h₁ : |e₁| *t^2 ≤ 2*D*(2*D+1) := by
    have h := ratio_remainder ht0 (show t/2 ≤ t+(u-t) by linarith) haD huD
    rwa [show t+(a-t)=a by ring, show t+(u-t)=u by ring] at h
  have h₂ : |e₂| *t^2 ≤ 2*D*(2*D+1) := by
    have h := ratio_remainder ht0 (show t/2 ≤ t+(v-t) by linarith) huD hvD
    rwa [show t+(u-t)=u by ring, show t+(v-t)=v by ring] at h
  have h₃ : |e₃| *t^2 ≤ 2*D+1+D*(D+1) := by
    have he : e₃*t^2 = 2*x-1+x*(x-1)/t := by
      dsimp [e₃,x]
      field_simp
      <;> ring
    rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,he]
    have he₁ : |2*x-1| ≤ 2*D+1 := by
      have h := abs_sub (2*x) (1:ℝ)
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),abs_one] at h
      linarith only [h,hxD]
    have he₂ : |x*(x-1)/t| ≤ D*(D+1) := by
      rw [abs_div,abs_of_pos ht0,div_le_iff₀ ht0]
      have h := abs_sub x (1:ℝ)
      rw [abs_one] at h
      exact (abs_product hxD (show |x-1| ≤ D+1 by linarith only [h,hxD])).trans
        (by simpa using mul_le_mul_of_nonneg_left ht (show 0 ≤ D*(D+1) by positivity))
    linarith only [abs_add_le (2*x-1) (x*(x-1)/t),he₁,he₂]
  have weighted (e w K : ℝ) (he : |e| *t^2 ≤ K) (hw : |w| ≤ 1) :
      |e*w/2| *t^2 ≤ K/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    have h := mul_le_mul_of_nonneg_left hw (abs_nonneg e)
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),he]
  have identity : triple a u v p q r - tripleApprox t a u v p q r =
      (S/2-(x^2+y^2+z^2)/(4*t)) - e₁*p/2-e₂*q/2-e₃*r/2 := by
    unfold triple tripleApprox
    dsimp only
    rw [prod]
    dsimp [e₁,e₂,e₃,S,x,y,z]
    ring
  rw [identity,le_div_iff₀ (sq_pos_of_pos ht0)]
  have h := abs_sub (S/2-(x^2+y^2+z^2)/(4*t)-e₁*p/2-e₂*q/2) (e₃*r/2)
  have h' := abs_sub (S/2-(x^2+y^2+z^2)/(4*t)-e₁*p/2) (e₂*q/2)
  have h'' := abs_sub (S/2-(x^2+y^2+z^2)/(4*t)) (e₁*p/2)
  unfold tripleError A at *
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
    mul_le_mul_of_nonneg_right h' (sq_nonneg t),mul_le_mul_of_nonneg_right h'' (sq_nonneg t),
    hlead,weighted e₁ p _ h₁ hp,weighted e₂ q _ h₂ hq,weighted e₃ r _ h₃ hr]


/-- The window in the paper, with both denominations and all three ratios. -/
def threeSet (n : ℕ) (t : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun C =>
    C.1 < C.2 ∧ spread t [C.2,C.1] n ≤ width 2

theorem mem_threeSet {n a b : ℕ} {t : ℝ} :
    (a,b) ∈ threeSet n t ↔ Valid [b,a] n ∧ spread t [b,a] n ≤ width 2 := by
  classical
  simp only [threeSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Valid]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,⟨hb,hbn⟩⟩,hab,hs⟩
    exact ⟨⟨hb,hbn,ha,by omega,by omega⟩,hs⟩
  · rintro ⟨⟨hb,hbn,ha,hab,_⟩,hs⟩
    exact ⟨⟨⟨ha,by omega⟩,⟨hb,hbn⟩⟩,by omega,hs⟩

def Q (n : ℕ) (t : ℝ) (C : ℕ × ℕ) : ℝ :=
  let (a,b) := C
  tripleApprox t a ((b:ℝ)/a) ((n:ℝ)/b) (P (frac a b))
    (P (frac b n)) (P (frac a (n%b)) - frac b n * P (frac a b))

private theorem three_uniform {n a b : ℕ} {t D : ℝ} (ht : 1 ≤ t)
    (root : t^3 = n) (v : Valid [b,a] n)
    (hband : All (Band t D) [b,a] n) :
    |mean [b,a] n - Q n t (a,b)| ≤ tripleError D/t^2 := by
  have ha : (0:ℝ) < a := by
    exact_mod_cast (show 0 < a by have := v.2.2.1; omega)
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by have := v.1; omega)
  have hn := vp v
  have prod : (a:ℝ)*((b:ℝ)/a)*((n:ℝ)/b) = t^3 := by rw [root]; field_simp
  have hbnd {d j : ℕ} (hd : (0:ℝ) < d) : 0 ≤ P (frac d j) ∧ P (frac d j) ≤ 1/4 := by
    obtain ⟨hl,hu⟩ := frac_mem hd j
    unfold P
    exact ⟨mul_nonneg hl (by linarith),by nlinarith only [sq_nonneg (frac d j-1/2)]⟩
  have hp := hbnd (j:=b) ha
  have hq := hbnd (j:=n) hb
  have hr := hbnd (j:=n%b) ha
  have hf := frac_mem hb n
  have h₁ : |P (frac a b)| ≤ 1 := by rw [abs_of_nonneg hp.1]; linarith only [hp.2]
  have h₂ : |P (frac b n)| ≤ 1 := by rw [abs_of_nonneg hq.1]; linarith only [hq.2]
  have h₃ : |P (frac a (n%b)) - frac b n * P (frac a b)| ≤ 1 := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hr.1,hp.2,mul_le_of_le_one_left hp.1 hf.2.le]
    · linarith only [hr.2,mul_nonneg hf.1 hp.1]
  rw [three_exact ha hb hn]
  exact triple_uniform_algebra ht prod hband.2.1.1 hband.1.1
    hband.2.2.2.2 hband.2.1.2.2 hband.1.2.2 h₁ h₂ h₃

/-- The minimum over the paper's explicit three-coin window approximates the
global optimum with error of order t⁻². -/
theorem three_window {n a b : ℕ} {t : ℝ} (hn : 3 ≤ n)
    (ht : threshold 2 ≤ t) (hwide : 2*width 2 ≤ t) (root : t^3 = n)
    (opt : Optimal n 3 [b,a]) :
    ∃ C ∈ threeSet n t, (∀ D ∈ threeSet n t, Q n t C ≤ Q n t D) ∧
      |mean [b,a] n - Q n t C| ≤ tripleError (width 2)/t^2 := by
  have ha := mem_threeSet.mpr ⟨opt.1,(oscillation (m:=2) (by decide) hn ht root opt).1⟩
  have ht1 : 1 ≤ t := by linarith [(max_le_iff.mp ht).1]
  obtain ⟨C,hC,hQ⟩ := Finset.exists_min_image (threeSet n t) (Q n t) ⟨(a,b),ha⟩
  refine ⟨C,hC,hQ,finite_min_error (f:=fun D : ℕ × ℕ => mean [D.2,D.1] n)
    ha hC ?_ hQ ?_⟩
  · intro D hD
    rcases D with ⟨d,e⟩
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast opt.2.2 [e,d] (mem_threeSet.mp hD).1 rfl)
      (by positivity)
  · rintro ⟨d,e⟩ hD
    obtain ⟨v,hspread⟩ := mem_threeSet.mp hD
    have H := (spread_le.mp hspread).imp fun x hx => by
      obtain ⟨hl,hu⟩ := abs_le.mp hx
      exact (show Band t (width 2) x from
        ⟨by linarith only [hl,hwide],by linarith only [hu,hwide,ht1],hx⟩)
    exact three_uniform ht1 root v H

end Coins
