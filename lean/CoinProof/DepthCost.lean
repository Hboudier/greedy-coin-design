import CoinProof.Truncation

noncomputable section
namespace Coins

/-- Truncate the actual one-branch column recurrence at a digit depth,
retaining exact lower-prefix corrections in the retained terms. -/
def depthColumn : ℕ → List ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 0
  | _+1, [], a, L => column [] a L
  | h+1, d::cs, a, L =>
    -(a:ℝ)*(((a:ℝ)/d-1)*P (frac a L)/2+frac a L*correction cs d a)
      +depthColumn h cs d (L%a)

theorem depth_column_bound (h : ℕ) {cs : List ℕ} {a : ℕ} {t D K : ℝ}
    (ht : 1 ≤ t) (v : Valid cs a) (b : All (Band t D) cs a)
    (hk : 1+2*((cs.length:ℝ)+1) ≤ K) (L : ℕ) :
    |column cs a L-depthColumn h cs a L| *t^h ≤ 2^h*K*t*a := by
  have hp : 0 < t := by linarith
  have hK : 0 ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) cs.length]
  induction h generalizing cs a L with
  | zero =>
    rw [depthColumn,sub_zero,pow_zero,mul_one,pow_zero,one_mul,column_eq v]
    have hu := J_bound v (b.imp (fun _ hx => hx.2.1)) L
    apply hu.trans
    rw [mul_comm (K*t)]
    apply mul_le_mul_of_nonneg_left _ (vp v).le
    linarith only [mul_le_mul_of_nonneg_right hk hp.le,ht]
  | succ h ih =>
    cases cs with
    | nil =>
      rw [depthColumn,sub_self,abs_zero,zero_mul]
      positivity
    | cons d cs =>
      have hv := valid_up v.2.2 (Nat.sub_le d 1)
      have hr := (le_div_iff₀ (vp hv)).mp b.1.1
      rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hk
      have hk' : 1+2*((cs.length:ℝ)+1) ≤ K := by linarith
      have h₁ := ih hv b.2 hk' (L%a)
      rw [column,depthColumn,add_sub_add_left_eq_sub,pow_succ t,← mul_assoc,pow_succ (2:ℝ)]
      apply (mul_le_mul_of_nonneg_right h₁ hp.le).trans
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℝ)^h*K*t by positivity)]

/-- Lower-prefix approximations are supplied in reverse column order.
The head is the cost correction of the next smaller prefix. -/
def approxColumn : ℕ → List ℕ → ℕ → ℕ → List ℝ → ℝ
  | 0, _, _, _, _ => 0
  | _+1, [], a, L, _ => column [] a L
  | h+1, d::cs, a, L, es =>
    -(a:ℝ)*(((a:ℝ)/d-1)*P (frac a L)/2+frac a L*es.headD 0)
      +approxColumn h cs d (L%a) es.tail

def rowCorrections (h : ℕ) : List ℕ → ℕ → List ℝ
  | [], _ => [0]
  | a::cs, n =>
    let es := rowCorrections h cs a
    approxColumn h cs a n es / n :: es

def RowError (h : ℕ) (t K : ℝ) : List ℕ → ℕ → List ℝ → Prop
  | [], _, _ => True
  | a::cs, n, es => |correction cs a n-es.headD 0| *t^h ≤ K ∧
      RowError h t K cs a es.tail

theorem row_error_mono {h : ℕ} {t K K' : ℝ} {cs : List ℕ} {n : ℕ} {es : List ℝ}
    (e : RowError h t K cs n es) (le : K ≤ K') : RowError h t K' cs n es := by
  induction cs generalizing n es with
  | nil => trivial
  | cons a cs ih => exact ⟨e.1.trans le,ih e.2⟩

theorem approx_column_bound (depth h : ℕ) {cs : List ℕ} {a : ℕ} {t K : ℝ} {es : List ℝ}
    (ht : 1 ≤ t) (hk : 0 ≤ K) (v : Valid cs a)
    (e : RowError h t K cs a es) (L : ℕ) :
    |depthColumn depth cs a L-approxColumn depth cs a L es| *t^h ≤
      (cs.length:ℝ)*K*a := by
  have hp : 0 < t := by linarith
  induction depth generalizing cs a L es with
  | zero => simp [depthColumn,approxColumn]; positivity
  | succ depth ih =>
    cases cs with
    | nil => simp [depthColumn,approxColumn]
    | cons d cs =>
      have hv := valid_up v.2.2 (Nat.sub_le d 1)
      have ha := vp v
      have hd : (d:ℝ) ≤ a := by
        have h := v.2.1
        exact_mod_cast h
      obtain ⟨hf,hf'⟩ := frac_mem ha L
      have he : depthColumn (depth+1) (d::cs) a L-approxColumn (depth+1) (d::cs) a L es =
        -(a:ℝ)*frac a L*(correction cs d a-es.headD 0)+
        (depthColumn depth cs d (L%a)-approxColumn depth cs d (L%a) es.tail) := by
        rw [depthColumn,approxColumn]
        ring
      rw [he]
      apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le h)).trans
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_nonneg hf,add_mul]
      have h₁ : (a:ℝ)*frac a L*(|correction cs d a-es.headD 0| *t^h) ≤ a*K := by
        apply (mul_le_mul_of_nonneg_left e.1 (mul_nonneg ha.le hf)).trans
        nlinarith only [mul_le_mul_of_nonneg_right hf'.le (mul_nonneg ha.le hk)]
      have h₂ := ih hv e.2 (L%a)
      have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ (cs.length:ℝ)*K by positivity)
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [h₁,h₂,h₃]

def rowCap (h : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => rowCap h j+2*2^h*(1+2*((j:ℝ)+1))+2*(j:ℝ)*rowCap h j

theorem rowCap_nonneg (h j : ℕ) : 0 ≤ rowCap h j := by
  induction j with
  | zero => simp [rowCap]
  | succ j ih => rw [rowCap]; positivity

theorem rowCap_step (h j : ℕ) : rowCap h j ≤ rowCap h (j+1) := by
  rw [rowCap]
  have hnn := rowCap_nonneg h j
  linarith only [show 0 ≤ 2*(2:ℝ)^h*(1+2*((j:ℝ)+1)) by positivity,
    show 0 ≤ 2*(j:ℝ)*rowCap h j by positivity]

/-- Every approximate correction computed by the d-row recurrence differs
from its true correction by O(t^(-d)), uniformly over the ratio band.
The constants are explicit and depend only on depth and list length. -/
theorem row_corrections_bound (h : ℕ) {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (v : Valid cs n) (b : All (Band t D) cs n) :
    RowError h t (rowCap h cs.length) cs n (rowCorrections h cs n) := by
  induction cs generalizing n with
  | nil => trivial
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have hn := vp v
    have ha := vp hv
    have hp : 0 < t := by linarith
    have hr := (le_div_iff₀ ha).mp b.1.1
    let es := rowCorrections h cs a
    let K := rowCap h cs.length
    have hK : 0 ≤ K := rowCap_nonneg _ _
    have hl := ih hv b.2
    have h₁ := depth_column_bound h ht hv b.2 (K := 1+2*((cs.length:ℝ)+1)) le_rfl n
    have h₂ := approx_column_bound h h ht hK hv hl n
    have hc : |column cs a n-approxColumn h cs a n es| *t^h ≤
        2^h*(1+2*((cs.length:ℝ)+1))*t*a+(cs.length:ℝ)*K*a := by
      rw [show column cs a n-approxColumn h cs a n es =
        (column cs a n-depthColumn h cs a n)+(depthColumn h cs a n-approxColumn h cs a n es) by ring]
      apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le h)).trans
      rw [add_mul]
      exact add_le_add h₁ h₂
    change |correction cs a n-approxColumn h cs a n es/n| *t^h ≤ rowCap h (cs.length+1) ∧
      RowError h t (rowCap h (cs.length+1)) cs a es
    refine ⟨?_,row_error_mono hl (rowCap_step h cs.length)⟩
    rw [← column_correction hv,← sub_div,abs_div,abs_of_pos hn,div_mul_eq_mul_div,div_le_iff₀ hn,rowCap]
    have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℝ)^h*(1+2*((cs.length:ℝ)+1)) by positivity)
    have hl' : (cs.length:ℝ)*K*a ≤ 2*(cs.length:ℝ)*K*n := by
      have hta : (a:ℝ) ≤ t*a := by nlinarith only [mul_le_mul_of_nonneg_right ht ha.le]
      have hh := mul_le_mul_of_nonneg_left (hta.trans (by linarith only [hr] : t*a ≤ 2*n))
        (show 0 ≤ (cs.length:ℝ)*K by positivity)
      linarith
    change _ ≤ (K+2*2^h*(1+2*((cs.length:ℝ)+1))+2*(cs.length:ℝ)*K)*n
    linarith only [hc,hh,hl',mul_nonneg hK hn.le]

/-- Cost obtained from the smooth truncated row recursion evaluated at
the actual greedy fractions. -/
def rowApproxMean (h : ℕ) (cs : List ℕ) (n : ℕ) : ℝ :=
  (ratioSum cs n-((cs.length:ℝ)+1))/2+(rowCorrections h cs n).sum

private theorem row_total_correction_error {h : ℕ} {t K : ℝ} (ht : 0 ≤ t)
    {cs : List ℕ} {n : ℕ} (e : RowError h t K cs n (rowCorrections h cs n)) :
    |errorSum cs n-(rowCorrections h cs n).sum| *t^h ≤ (cs.length:ℝ)*K := by
  induction cs generalizing n with
  | nil => simp [errorSum,rowCorrections]
  | cons a cs ih =>
    let es := rowCorrections h cs a
    let x := approxColumn h cs a n es/n
    have e₁ : |correction cs a n-x| *t^h ≤ K := e.1
    have e₂ := ih e.2
    rw [errorSum,rowCorrections,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    change |correction cs a n+errorSum cs a-(x+es.sum)| *t^h ≤ _
    rw [show correction cs a n+errorSum cs a-(x+es.sum) =
      (correction cs a n-x)+(errorSum cs a-es.sum) by ring]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg ht h)).trans
    rw [add_mul]
    exact (add_le_add e₁ e₂).trans_eq (by ring)

/-- Truncate the actual greedy cost after any number of rows, with
an explicit uniform bound for the sum of the discarded corrections. -/
theorem row_approx_mean_error (h : ℕ) {cs : List ℕ} {N : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid cs N) (band : All (Band T D) cs N) :
    |mean cs N-rowApproxMean h cs N| *T^h ≤ (cs.length:ℝ)*rowCap h cs.length := by
  rw [rowApproxMean,signed_total cs N v]
  have eq : (ratioSum cs N-((cs.length:ℝ)+1))/2+errorSum cs N-
      ((ratioSum cs N-((cs.length:ℝ)+1))/2+(rowCorrections h cs N).sum) =
      errorSum cs N-(rowCorrections h cs N).sum := by ring
  rw [eq]
  exact row_total_correction_error (by linarith) (row_corrections_bound h ht v band)

/-- For the scale used at active depth `d`, retaining both following
layers leaves an absolute remainder of order `T⁻³`. The two included
layers are kept in exact recursive form. -/
theorem two_layer_row_remainder (d : ℕ) (hd : 1 ≤ d) {cs : List ℕ} {N : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid cs N) (band : All (Band T D) cs N) :
    |T^(d-1)*mean cs N-T^(d-1)*rowApproxMean d cs N-
      T^(d-1)*(rowApproxMean (d+2) cs N-rowApproxMean d cs N)| ≤
      (cs.length:ℝ)*rowCap (d+2) cs.length/T^3 := by
  have hp : 0 < T := by linarith
  rw [show T^(d-1)*mean cs N-T^(d-1)*rowApproxMean d cs N-
      T^(d-1)*(rowApproxMean (d+2) cs N-rowApproxMean d cs N) =
      (mean cs N-rowApproxMean (d+2) cs N)*T^(d-1) by ring,
    abs_mul,abs_of_nonneg (pow_nonneg hp.le _),le_div_iff₀ (pow_pos hp _),
    mul_assoc,← pow_add,show (d-1)+3=d+2 by omega]
  exact row_approx_mean_error (d+2) ht v band

end Coins
