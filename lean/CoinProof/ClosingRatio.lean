import CoinProof.Construct

noncomputable section
namespace Coins

private def logSum (t : ℝ) : List ℕ → ℕ → ℝ
  | [], n => t*Real.log ((n:ℝ)/t)
  | a::cs, n => t*Real.log (((n:ℝ)/a)/t)+logSum t cs a

private theorem logSum_eq {cs : List ℕ} {n : ℕ} {t : ℝ}
    (ht : 0 < t) (v : Valid cs n) :
    logSum t cs n = t*(Real.log n - (cs.length+1:ℝ)*Real.log t) := by
  induction cs generalizing n with
  | nil =>
    rw [logSum, Real.log_div (vp v).ne' ht.ne']
    simp
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    rw [logSum, ih hv,Real.log_div (div_pos (vp v) ha).ne' ht.ne',
      Real.log_div (vp v).ne' ha.ne',List.length_cons]
    push_cast
    ring

private theorem logSum_bound {cs : List ℕ} {n : ℕ} {t : ℝ}
    (ht : 0 < t) (b : All (Band t 2) cs n) :
    |logSum t cs n| ≤ 4*(cs.length+1:ℝ) := by
  have step (x : ℝ) (hx : Band t 2 x) : |t*Real.log (x/t)| ≤ 4 := by
    have hp : 0 < x := by linarith [hx.1]
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp ht)) ht.le
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hp)) ht.le
    rw [show t*(x/t-1) = x-t by field_simp] at h₁
    rw [show t/x = (x/t)⁻¹ by field_simp, Real.log_inv] at h₂
    have he : t*((x/t)⁻¹-1) = (t/x)*(t-x) := by field_simp
    rw [he] at h₂
    have hh : t/x ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hx.1])
    have hd := abs_le.mp hx.2.2
    have hprod := mul_le_mul (show t-x ≤ 2 by linarith only [hd.1]) hh
      (div_nonneg ht.le hp.le) (by norm_num : (0:ℝ) ≤ 2)
    exact abs_le.mpr ⟨by linarith only [h₂,hprod],by linarith only [h₁,hd.2]⟩
  induction cs generalizing n with
  | nil => simpa [logSum] using step n b
  | cons a cs ih =>
    rw [logSum,List.length_cons]
    push_cast
    linarith only [abs_add_le (t*Real.log (((n:ℝ)/a)/t)) (logSum t cs a),
      step _ b.1, ih b.2]

def linearRadius (j : ℕ) : ℝ := 8*((j:ℝ)+2)

theorem finish_prefix_linear {cs : List ℕ} {a n : ℕ} {t : ℝ}
    (ht : 8 ≤ t) (v : Valid cs (a-1)) (b : All (Band t 2) cs a)
    (root : t^(cs.length+1+1) = n) (big : 2*linearRadius cs.length ≤ t) :
    Valid (a::cs) n ∧ All (Band t (linearRadius cs.length)) (a::cs) n := by
  have hp : 0 < t := by linarith
  have ha := vp (valid_up v (Nat.sub_le a 1))
  have hn : (0:ℝ) < n := by rw [← root]; positivity
  let x := (n:ℝ)/a
  have hx : 0 < x := div_pos hn ha
  have H := logSum_bound hp b
  have e : t*Real.log (x/t) = -logSum t cs a := by
    have h := congrArg Real.log root
    rw [Real.log_pow] at h
    push_cast at h
    rw [logSum_eq hp (valid_up v (Nat.sub_le a 1)),Real.log_div hx.ne' hp.ne']
    unfold x
    rw [Real.log_div hn.ne' ha.ne']
    linarith only [congrArg (fun z : ℝ => t*z) h]
  rw [← abs_neg,← e] at H
  obtain ⟨hl,hu⟩ := abs_le.mp H
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hp)) hp.le
  have he : t*(x/t-1) = x-t := by field_simp
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hx)) hp.le
  have h₂' : -t*Real.log (x/t) ≤ t*(t/x-1) := by
    have eLog : Real.log (t/x) = -Real.log (x/t) := by
      rw [Real.log_div hp.ne' hx.ne',Real.log_div hx.ne' hp.ne']
      ring
    rw [eLog] at h₂
    linarith only [h₂]
  have hupper : x-t ≤ linearRadius cs.length := by
    unfold linearRadius
    have h : (x-t)*t ≤ x*(t*Real.log (x/t)) := by
      have hh := mul_le_mul_of_nonneg_right h₂' hx.le
      rw [show t*(t/x-1)*x = -(x-t)*t by field_simp; ring] at hh
      linarith only [hh]
    have hcap : x ≤ 2*t := by
      have h' := mul_le_mul_of_nonneg_left hu hx.le
      by_contra! hh
      have h'' := mul_lt_mul_of_pos_right (show 4*(cs.length+1:ℝ) < t/2 by
        unfold linearRadius at big
        linarith) hx
      linarith only [h,h',h'',mul_lt_mul_of_pos_right hh hp]
    rcases le_or_gt 0 (t*Real.log (x/t)) with hnon|hneg
    · have h' := mul_le_mul_of_nonneg_right hcap hnon
      have hu' := (mul_le_mul_right hp).mp (show (x-t)*t ≤ 2*(t*Real.log (x/t))*t by linarith only [h,h'])
      linarith only [hu',hu]
    · -- For a negative logarithm the lower estimate suffices; only the upper bound is needed.
      have hxle : x ≤ t := by
        have h' := mul_neg_of_pos_of_neg hx hneg
        by_contra! hgt
        linarith only [h,h',mul_pos (sub_pos.mpr hgt) hp]
      linarith only [hxle,Nat.cast_nonneg (α:=ℝ) cs.length]
  have hlower : -(linearRadius cs.length) ≤ x-t := by
    unfold linearRadius
    linarith only [hl,h₁,Nat.cast_nonneg (α:=ℝ) cs.length]
  have hna : 1 ≤ x := by
    linarith only [hlower,big,ht]
  have ha' : 0 < a-1 := by exact_mod_cast vp v
  have han : a ≤ n := by
    change 1 ≤ (n:ℝ)/a at hna
    exact_mod_cast (one_le_div ha).mp hna
  have hr : 2 ≤ linearRadius cs.length := by unfold linearRadius; linarith [Nat.cast_nonneg (α:=ℝ) cs.length]
  have hxband : Band t (linearRadius cs.length) x :=
    ⟨by linarith only [hlower,big],by linarith only [hupper,big,ht],abs_le.mpr ⟨hlower,hupper⟩⟩
  exact ⟨⟨by omega,han,v⟩,hxband,
    b.imp fun _ hx' => ⟨hx'.1,hx'.2.1,hx'.2.2.trans hr⟩⟩

end Coins
