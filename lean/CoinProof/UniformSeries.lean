import CoinProof.ColumnStep
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Coins

structure Series3 where
  c : ℝ
  l : ℝ
  q : ℝ

def Series3.val (p : Series3) (t : ℝ) := p.c + p.l/t + p.q/t^2

def Fits (t x K : ℝ) (p : Series3) :=
  |p.c| ≤ K ∧ |p.l| ≤ K ∧ |p.q| ≤ K ∧ |x-p.val t| *t^3 ≤ K

def combine (p r : Series3) (f : ℝ) : Series3 :=
  ⟨p.c-f*r.c,p.l-f*r.l,p.q-f*r.q⟩

theorem weighted_difference {x y K f : ℝ} (a : |x| ≤ K) (b : |y| ≤ K)
    (hf : |f| ≤ 1) : |x-f*y| ≤ 2*K := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [a,b,mul_le_mul_of_nonneg_right hf (abs_nonneg y)]

theorem fits_combine {t x y K f : ℝ} {p r : Series3}
    (ht : 0 < t) (hx : Fits t x K p) (hy : Fits t y K r) (hf : |f| ≤ 1) :
    Fits t (x-f*y) (2*K) (combine p r f) := by
  refine ⟨weighted_difference hx.1 hy.1 hf,weighted_difference hx.2.1 hy.2.1 hf,
    weighted_difference hx.2.2.1 hy.2.2.1 hf,?_⟩
  have he : x-f*y-(combine p r f).val t = (x-p.val t)-f*(y-r.val t) := by
    simp only [Series3.val,combine]
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_pos ht 3).le).trans
  rw [abs_mul,add_mul,mul_assoc]
  linarith only [hx.2.2.2,hy.2.2.2,mul_le_mul_of_nonneg_right hf
    (mul_nonneg (abs_nonneg (y-r.val t)) (pow_pos ht 3).le)]

def raiseSeries (t r R z : ℝ) (p : Series3) : Series3 :=
  let l := (r-R-1)*z + p.c
  ⟨z,l,p.l-(R-t)*l⟩

def seriesCap (D K : ℝ) :=
  let L := 2*D+1+K
  let Q := K+D*L
  1+L+Q+2*(2*K+D*Q)

set_option maxHeartbeats 800000 in
theorem fits_raise {t r R z x D K : ℝ} {p : Series3}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (hk : 0 ≤ K) (hr : Band t D r)
    (hR : Band t D R) (hz : |z| ≤ 1) (hx : Fits t x K p) :
    Fits t (((r-1)*z+x)/R) (seriesCap D K) (raiseSeries t r R z p) := by
  have hp : 0 < t := by linarith
  have hpos : 0 < R := by linarith [hR.1]
  let L := 2*D+1+K
  let Q := K+D*L
  let l := (r-R-1)*z+p.c
  let q := p.l-(R-t)*l
  have hL : 0 ≤ L := by unfold L; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hdiff : |r-R-1| ≤ 2*D+1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hr.2.2
    obtain ⟨h₃,h₄⟩ := abs_le.mp hR.2.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : |l| ≤ L := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hz).trans hdiff) hx.1
  have hq : |q| ≤ Q := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hx.2.1 (mul_le_mul hR.2.2 hl (abs_nonneg _) hd)
  have hc : seriesCap D K = 1+L+Q+2*(2*K+D*Q) := rfl
  have hD := mul_nonneg hd hQ
  change |z| ≤ _ ∧ |l| ≤ _ ∧ |q| ≤ _ ∧ _
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  let E := ((r-1)*z+x)/R-(raiseSeries t r R z p).val t
  have he : E*R*t^2 = (x-p.val t)*t^2 + (p.q-(R-t)*q) := by
    simp only [E,q,l,Series3.val,raiseSeries]
    field_simp
    ring
  have hlow : |x-p.val t| *t^2 ≤ K := by
    have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg (x-p.val t)) (sq_nonneg t))
    linarith only [hh,hx.2.2.2]
  have hlast : |p.q-(R-t)*q| ≤ K+D*Q := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hx.2.2.1 (mul_le_mul hR.2.2 hq (abs_nonneg _) hd)
  have hbound := abs_add_le ((x-p.val t)*t^2) (p.q-(R-t)*q)
  rw [← he,abs_mul,abs_mul,abs_mul,abs_of_pos hpos,abs_of_nonneg (sq_nonneg t)] at hbound
  change |E| *t^3 ≤ _
  linarith only [hbound,hlow,hlast,hc,hL,hQ,
    mul_le_mul_of_nonneg_left hR.1 (mul_nonneg (abs_nonneg E) (sq_nonneg t))]

def layerCap (D : ℝ) : ℕ → ℝ
  | 0 => seriesCap D 0
  | j+1 => seriesCap D (2*layerCap D j)

theorem layerCap_nn {D : ℝ} (hd : 0 ≤ D) (j : ℕ) : 0 ≤ layerCap D j := by
  induction j with
  | zero => rw [layerCap]; simp only [seriesCap]; positivity
  | succ j ih => rw [layerCap]; simp only [seriesCap]; positivity

def columnSeries (t : ℝ) : List ℕ → ℕ → ℕ → ℕ → Series3
  | [], a, n, L => raiseSeries t a ((n:ℝ)/a) (-P (frac a L)/2) ⟨0,0,0⟩
  | d::cs, a, n, L => raiseSeries t ((a:ℝ)/d) ((n:ℝ)/a) (-P (frac a L)/2)
      (combine (columnSeries t cs d a (L%a)) (columnSeries t cs d a a) (frac a L))

theorem column_series_bound {cs : List ℕ} {a n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (v : Valid (a::cs) n)
    (b : All (Band t D) (a::cs) n) (L : ℕ) :
    Fits t (J cs a L/n) (layerCap D cs.length) (columnSeries t cs a n L) := by
  induction cs generalizing a n L with
  | nil =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    have hn := vp v
    obtain ⟨hl,hu⟩ := frac_mem ha L
    have hz : abs (-P (frac a L)/2) ≤ 1 := by
      unfold P
      have hmul := mul_nonneg hl (sub_nonneg.mpr hu.le)
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (frac a L)],by linarith⟩
    have hz' : Fits t 0 0 ⟨0,0,0⟩ := by simp [Fits,Series3.val]
    rw [columnSeries,List.length_nil,layerCap,← column_eq hv,column]
    convert fits_raise ht hd le_rfl (show Band t D a from b.2) b.1 hz hz' using 1
    field_simp
    ring
  | cons d cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    have hn := vp v
    have h₁ := ih hv b.2 (L%a)
    have h₂ := ih hv b.2 a
    obtain ⟨hl,hu⟩ := frac_mem ha L
    have hf : |frac a L| ≤ 1 := by rw [abs_of_nonneg hl]; exact hu.le
    have hz : abs (-P (frac a L)/2) ≤ 1 := by
      unfold P
      have hmul := mul_nonneg hl (sub_nonneg.mpr hu.le)
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (frac a L)],by linarith⟩
    have hc := fits_combine (by linarith : 0 < t) h₁ h₂ hf
    rw [columnSeries,List.length_cons,layerCap,signed_column_step hv]
    convert fits_raise ht hd (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (layerCap_nn hd cs.length))
      b.2.1 b.1 hz hc using 1
    field_simp

def plusSeries (p q : Series3) : Series3 := ⟨p.c+q.c,p.l+q.l,p.q+q.q⟩

theorem fits_add {t x y K M : ℝ} {p q : Series3}
    (ht : 0 < t) (hx : Fits t x K p) (hy : Fits t y M q) :
    Fits t (x+y) (K+M) (plusSeries p q) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
    (abs_add_le _ _).trans (add_le_add hx.2.1 hy.2.1),
    (abs_add_le _ _).trans (add_le_add hx.2.2.1 hy.2.2.1),?_⟩
  have he : x+y-(plusSeries p q).val t = (x-p.val t)+(y-q.val t) := by
    simp only [Series3.val,plusSeries]
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos ht 3).le).trans
  rw [add_mul]
  exact add_le_add hx.2.2.2 hy.2.2.2

def corrSeries (t : ℝ) : List ℕ → ℕ → Series3
  | [], _ => ⟨0,0,0⟩
  | a::cs, n => plusSeries (columnSeries t cs a n n) (corrSeries t cs a)

def corrCap (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => layerCap D j + corrCap D j

theorem correction_series_bound {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n) :
    Fits t (errorSum cs n) (corrCap D cs.length) (corrSeries t cs n) := by
  induction cs generalizing n with
  | nil => simp [Fits,errorSum,corrSeries,corrCap,Series3.val]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    rw [errorSum,corrSeries,List.length_cons,corrCap]
    exact fits_add (by linarith : 0 < t) (column_series_bound ht hd v b n) (ih hv b.2)

def gapSeries (t y : ℝ) : Series3 := ⟨0,(y-t)^2/4,-(y-t)^3/6⟩

def gapCap (D : ℝ) := D^2+D^3+D^4

set_option maxHeartbeats 1000000 in
theorem gap_series_bound {t D y : ℝ} (ht : 0 < t) (hd : 0 ≤ D) (b : Band t D y) :
    Fits t (gap t y/2) (gapCap D) (gapSeries t y) := by
  let f := fun x : ℝ => x-t-t*(Real.log x-Real.log t)-(x-t)^2/(2*t)+(x-t)^3/(3*t^2)
  let s := Set.Icc (max (t-D) (t/2)) (t+D)
  have deriv : ∀ x ∈ s, HasDerivWithinAt f ((x-t)^3/(x*t^2)) s x := by
    intro x h
    have hx : 0 < x := by linarith [(le_max_right (t-D) (t/2)).trans h.1]
    have h₁ := (hasDerivAt_id' x).sub_const t
    have h₂ := ((Real.hasDerivAt_log hx.ne').sub_const (Real.log t)).const_mul t
    have h₃ := ((h₁.sub h₂).sub ((h₁.pow 2).div_const (2*t))).add
      ((h₁.pow 3).div_const (3*t^2))
    apply HasDerivAt.hasDerivWithinAt
    convert h₃ using 1
    norm_num
    field_simp
    ring
  have bound : ∀ x ∈ s, ‖(x-t)^3/(x*t^2)‖ ≤ 2*D^3/t^3 := by
    intro x h
    have hh := (le_max_right (t-D) (t/2)).trans h.1
    have hx : 0 < x := by linarith
    have hD : |x-t| ≤ D :=
      abs_le.mpr ⟨by linarith [(le_max_left (t-D) (t/2)).trans h.1],by linarith [h.2]⟩
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (by positivity : 0 < x*t^2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hD 3)
      (pow_pos ht 3).le,mul_le_mul_of_nonneg_left hh (show 0 ≤ D^3*t^2 by positivity)]
  have ts : t ∈ s := ⟨max_le (by linarith) (by linarith),by linarith⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp b.2.2
  have ys : y ∈ s := ⟨max_le (by linarith) b.1,by linarith⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound
    (convex_Icc _ _) ts ys
  have ft : f t = 0 := by simp [f]
  rw [ft,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hy : 0 < y := by linarith [b.1]
  have he : gap t y/2-(gapSeries t y).val t = f y/2 := by
    simp only [gap,Real.log_div hy.ne' ht.ne',gapSeries,Series3.val,f]
    ring
  have hd₂ := sq_nonneg D
  have hd₃ : 0 ≤ D^3 := by positivity
  have hd₄ : 0 ≤ D^4 := by positivity
  unfold gapCap
  refine ⟨by simp only [gapSeries,abs_zero]; positivity,?_,?_,?_⟩
  · simp only [gapSeries,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [pow_le_pow_left₀ (abs_nonneg _) b.2.2 2]
  · simp only [gapSeries,abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith [pow_le_pow_left₀ (abs_nonneg _) b.2.2 3]
  · rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hu := h.trans (mul_le_mul_of_nonneg_left b.2.2 (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hu
    linarith

def energySeries (t : ℝ) : List ℕ → ℕ → Series3
  | [], n => gapSeries t n
  | a::cs, n => plusSeries (gapSeries t ((n:ℝ)/a)) (energySeries t cs a)

theorem energy_series_bound {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 0 < t) (hd : 0 ≤ D) (b : All (Band t D) cs n) :
    Fits t (energy t cs n/2) (((cs.length:ℝ)+1)*gapCap D) (energySeries t cs n) := by
  induction cs generalizing n with
  | nil =>
    rw [energy,energySeries,List.length_nil,Nat.cast_zero,zero_add,one_mul]
    exact gap_series_bound ht hd b
  | cons a cs ih =>
    rw [energy,energySeries,add_div,List.length_cons,Nat.cast_add,Nat.cast_one,
      show ((cs.length:ℝ)+1+1)*gapCap D = gapCap D+((cs.length:ℝ)+1)*gapCap D by ring]
    exact fits_add ht (gap_series_bound ht hd b.1) (ih b.2)

def coefficients (t : ℝ) (cs : List ℕ) (n : ℕ) :=
  plusSeries (energySeries t cs n) (corrSeries t cs n)

def seriesError (D : ℝ) (m : ℕ) := ((m:ℝ)+1)*gapCap D+corrCap D m

def mainTerm (t : ℝ) (m : ℕ) := (((m:ℝ)+1)*t-((m:ℝ)+1))/2

def objective (fourth : Bool) (t : ℝ) (cs : List ℕ) (n : ℕ) :=
  let p := coefficients t cs n
  mainTerm t cs.length + (if fourth then p.val t else p.c+p.l/t)

def precisionBound (fourth : Bool) (t D : ℝ) (m : ℕ) :=
  if fourth then seriesError D m/t^3 else 2*seriesError D m/t^2

theorem uniform_objective_bound (fourth : Bool) {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n)
    (root : t^(cs.length+1) = n) :
    |mean cs n-objective fourth t cs n| ≤ precisionBound fourth t D cs.length := by
  have hp : 0 < t := by linarith
  have hf := fits_add hp (energy_series_bound hp hd b) (correction_series_bound ht hd v b)
  have he : energy t cs n/2+errorSum cs n = mean cs n-mainTerm t cs.length := by
    rw [root_energy hp v root,signed_total cs n v,mainTerm]
    ring
  rw [he] at hf
  let p := coefficients t cs n
  let K := seriesError D cs.length
  let X := mean cs n-mainTerm t cs.length
  change Fits t X K p at hf
  simp only [objective,← sub_sub]
  cases fourth with
  | true =>
    change |X-p.val t| ≤ K/t^3
    exact (le_div_iff₀ (by positivity)).mpr hf.2.2.2
  | false =>
    change |X-(p.c+p.l/t)| ≤ 2*K/t^2
    have hu : |X-p.val t| *t^2 ≤ K := by
      linarith only [hf.2.2.2,mul_le_mul_of_nonneg_left ht
        (mul_nonneg (abs_nonneg (X-p.val t)) (sq_nonneg t))]
    rw [show X-(p.c+p.l/t) = X-p.val t+p.q/t^2 by unfold Series3.val; ring]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_nonneg (sq_nonneg t),show 2*K = K+K by ring,add_div]
    exact add_le_add ((le_div_iff₀ (by positivity)).mpr hu)
      (div_le_div_of_nonneg_right hf.2.2.1 (sq_nonneg t))

theorem uniform_minimum_bound (fourth : Bool) (k : ℕ) {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (root : t^(k+1) = n)
    (s : Finset (List ℕ)) (a b : List ℕ) (ha : a ∈ s) (hb : b ∈ s)
    (opt : Optimal n (k+1) a)
    (win : ∀ c ∈ s, Valid c n ∧ c.length = k ∧ All (Band t D) c n)
    (mini : ∀ c ∈ s, objective fourth t b n ≤ objective fourth t c n) :
    |mean a n-objective fourth t b n| ≤ precisionBound fourth t D k := by
  refine finite_min_error (f := fun c => mean c n) (g := fun c => objective fourth t c n)
    ha hb ?_ mini ?_
  · intro c hc
    obtain ⟨v,l,_⟩ := win c hc
    exact div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 c v (by omega)) (vp v).le
  · intro c hc
    obtain ⟨v,l,w⟩ := win c hc
    simpa only [l] using uniform_objective_bound fourth ht hd v w (by rw [l]; exact root)

end Coins
