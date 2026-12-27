import CoinProof.Discrepancy

noncomputable section
namespace Coins

theorem greedy_le_ratioSum {cs : List ℕ} {a s : ℕ} (v : Valid cs a) (hs : s < a) :
    (greedy cs s:ℝ) ≤ ratioSum cs a := by
  induction cs generalizing a s with
  | nil => simpa [greedy,ratioSum] using (show (s:ℝ) ≤ a by exact_mod_cast hs.le)
  | cons d cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le d 1)
    have hd := vp hv
    have hu : (↑(s/d):ℝ) ≤ (a:ℝ)/d := (le_div_iff₀ hd).mpr
      (by exact_mod_cast (Nat.div_mul_le_self s d).trans hs.le)
    rw [greedy, ratioSum, Nat.cast_add]
    exact add_le_add hu (ih hv (Nat.mod_lt s (by exact_mod_cast hd)))

theorem segment_total {cs : List ℕ} {a r : ℕ} (v : Valid cs a)
    (j : ℕ) (hj : r+j ≤ a) :
    (total cs (r+j):ℝ)-total cs r ≤ j*ratioSum cs a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,total,Nat.cast_add,Nat.cast_succ]
    linarith only [ih (by omega),greedy_le_ratioSum v (by omega : r+j < a)]

theorem J_ratioSum {cs : List ℕ} {d : ℕ} (v : Valid cs d) (L : ℕ) :
    |J cs d L| ≤ (d:ℝ)*(1/8+ratioSum cs d/4) := by
  let r := L%d
  let M := ratioSum cs d
  let W := (total cs r:ℝ)
  let V := (total cs d:ℝ)-W
  have hd := vp v
  have hr : r ≤ d := (Nat.mod_lt L (by exact_mod_cast hd)).le
  have hr' : (r:ℝ) ≤ d := by exact_mod_cast hr
  have hnr : (0:ℝ) ≤ r := by positivity
  have hM : 0 ≤ M := (show (0:ℝ) ≤ greedy cs 0 by positivity).trans
    (greedy_le_ratioSum v (by exact_mod_cast hd : 0 < d))
  have hW : 0 ≤ W := by unfold W; positivity
  have hV : 0 ≤ V := by
    unfold V W
    exact sub_nonneg.mpr (by exact_mod_cast monotone_total cs hr)
  have h₁ : W ≤ r*M := by
    simpa [W,M,total] using segment_total (r:=0) v r (by simpa using hr)
  have h₂ : V ≤ ((d:ℝ)-r)*M := by
    have h := segment_total (r:=r) v (d-r) (by omega)
    rw [Nat.add_sub_of_le hr,Nat.cast_sub hr] at h
    exact h
  have hq : (d-r)*(r:ℝ)*M ≤ (d:ℝ)^2*M/4 := by
    nlinarith only [mul_nonneg (sq_nonneg ((d:ℝ)-2*r)) hM]
  have hpol : |(d-r)*W-r*V| ≤ (d:ℝ)^2*M/4 := by
    have hu := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr')
    have hl := mul_le_mul_of_nonneg_left h₂ hnr
    refine abs_le.mpr ⟨?_,?_⟩ <;> nlinarith only [hq,hu,hl,mul_nonneg hnr hV,
      mul_nonneg (sub_nonneg.mpr hr') hW]
  have e : (W-r*mean cs d)*(d:ℝ) = (d-r)*W-r*V := by
    unfold V mean
    field_simp
    <;> ring
  have hdisc : |W-r*mean cs d| ≤ (d:ℝ)*M/4 := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [← abs_of_pos hd,← abs_mul,e,abs_of_pos hd]
    linarith only [hpol]
  have htop : |(r:ℝ)*(d-r)/(2*d)| ≤ (d:ℝ)/8 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hnr (sub_nonneg.mpr hr')) (by positivity)),
      div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((d:ℝ)-2*r)]
  change |(r:ℝ)*(d-r)/(2*d)+W-r*mean cs d| ≤ _
  rw [add_sub_assoc]
  linarith only [abs_add_le ((r:ℝ)*(d-r)/(2*d)) (W-r*mean cs d), hdisc, htop]

/-- The signed nested correction, with the exact sum of the lower ratios in the bound. -/
theorem signed_nested_sharp {cs : List ℕ} {a d n : ℕ} (v : Valid (a::d::cs) n) :
    correction (d::cs) a n =
      -((a:ℝ)/d-1)/(2*((n:ℝ)/a))*P (frac a n) +
      (J cs d (n%a)-frac a n*J cs d a)/n ∧
    |(J cs d (n%a)-frac a n*J cs d a)/n| ≤
      (1/4+ratioSum cs d/2)/(((a:ℝ)/d)*((n:ℝ)/a)) := by
  have va := valid_up v.2.2 (Nat.sub_le a 1)
  have vd := valid_up va.2.2 (Nat.sub_le d 1)
  have ha := vp va
  have hd := vp vd
  have hn := vp v
  have h₁ := layer_eq ha hn hd (fun j => nested_prefix cs d j (by exact_mod_cast hd))
  constructor
  · apply (mul_right_cancel₀ (div_pos hn ha).ne')
    calc
      _ = ((n:ℝ)/a-a/d+1)*P (frac a n)/2 +
          (J cs d (n%a)-frac a n*J cs d a)/a - P (frac a n)/2*((n:ℝ)/a) := by linarith only [h₁]
      _ = _ := by field_simp; ring
  · have hf := frac_mem ha n
    rw [show ((a:ℝ)/d)*((n:ℝ)/a) = (n:ℝ)/d by field_simp,
      abs_div,abs_of_pos hn,div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hn.le
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hf.1]
    linarith only [J_ratioSum vd (n%a),J_ratioSum vd a,
      mul_le_of_le_one_left (abs_nonneg (J cs d a)) hf.2.le]

end Coins
