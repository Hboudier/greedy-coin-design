import CoinProof.NestedRealization

noncomputable section
namespace Coins

def closingRadius (m : ℕ) (D : ℝ) := 2*(2^(m+1)-1)*D

theorem closing_radius_ge {m : ℕ} {D : ℝ} (hd : 0 ≤ D) : D ≤ closingRadius m D := by
  have hh : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  rw [closingRadius,pow_succ]
  nlinarith only [mul_nonneg hd (sub_nonneg.mpr hh),hd]

theorem closing_band {cs : List ℕ} {a N : ℕ} {t D : ℝ}
    (ht : 2 ≤ t) (hd : 0 ≤ D) (v : Valid cs (a-1)) (b : All (Band t D) cs a)
    (root : t^(cs.length+1+1)=N) (wide : 2*closingRadius cs.length D ≤ t) :
    Valid (a::cs) N ∧ All (Band t (closingRadius cs.length D)) (a::cs) N := by
  let R := closingRadius cs.length D
  have hR : 0 ≤ R := hd.trans (closing_radius_ge hd)
  have hp : 0 < t := by linarith
  have hv := valid_up v (Nat.sub_le a 1)
  have ha := vp hv
  have h := product_growth hp hd hv b
  have he : |(a:ℝ)-t^(cs.length+1)| ≤ R/2*t^cs.length := by
    convert h using 1
    unfold R closingRadius
    ring
  have hhalf : t^(cs.length+1) ≤ 2*a := by
    have hh := (abs_le.mp he).1
    rw [pow_succ t cs.length] at hh ⊢
    change 2*R ≤ t at wide
    linarith only [hh,mul_le_mul_of_nonneg_right (show R ≤ t by linarith) (pow_nonneg hp.le cs.length)]
  have hx : |(N:ℝ)/a-t| ≤ R := by
    rw [show (N:ℝ)/a-t=((N:ℝ)-t*a)/a by field_simp,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    rw [show (N:ℝ)-t*a = -t*((a:ℝ)-t^(cs.length+1)) by rw [← root,pow_succ t (cs.length+1)]; ring,
      abs_mul,abs_neg,abs_of_pos hp]
    have h₁ := mul_le_mul_of_nonneg_left he hp.le
    have h₂ := mul_le_mul_of_nonneg_left hhalf hR
    rw [pow_succ t cs.length] at h₂
    linarith only [h₁,h₂]
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hna : 1 ≤ (N:ℝ)/a := by change 2*R ≤ t at wide; linarith
  have ha' : 0<a-1 := by exact_mod_cast vp v
  have han : a ≤ N := by exact_mod_cast (one_le_div ha).mp hna
  refine ⟨⟨by omega,han,v⟩,⟨⟨?_,?_,hx⟩,b.imp (fun _ hx' => ⟨hx'.1,hx'.2.1,hx'.2.2.trans (closing_radius_ge hd)⟩)⟩⟩
  all_goals change 2*R ≤ t at wide; linarith

theorem near_mass_bound {cs : List ℕ} {a : ℕ} {t θ : ℝ} (ht : 0 < t)
    (h : Near θ t cs a) : |mass cs a-(cs.length:ℝ)*θ| * t ≤ 2*(cs.length:ℝ) := by
  induction cs generalizing a with
  | nil => simp [mass]
  | cons d cs ih =>
    rw [mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      show frac d a+mass cs d-((cs.length:ℝ)+1)*θ =
        (frac d a-θ)+(mass cs d-(cs.length:ℝ)*θ) by ring]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht.le).trans
    rw [add_mul]
    linarith only [h.1,ih h.2]

def closingPhaseCap (m : ℕ) (D : ℝ) :=
  ((m:ℝ)+2)*2*(closingRadius m D)^2+2*(m:ℝ)

/-- The last ratio is forced by the integer endpoint. Under the zero
sum of the proposed centers its quotient is the prescribed one, once
the explicit phase-error bound is below the interior margin. -/
theorem finish_prescribed_prefix {cs : List ℕ} {a N q : ℕ} {t D θ : ℝ}
    (ht : 2 ≤ t) (hd : 0 ≤ D) (v : Valid cs (a-1)) (b : All (Band t D) cs a)
    (near : Near θ t cs a) (root : t^(cs.length+1+1)=N)
    (wide : 2*closingRadius cs.length D ≤ t)
    (sum : (firstRow cs a:ℝ)+q+((cs.length:ℝ)+1)*θ=((cs.length:ℝ)+2)*t)
    (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8)
    (small : closingPhaseCap cs.length D/t < 1/8) :
    Valid (a::cs) N ∧ All (Band t (closingRadius cs.length D)) (a::cs) N ∧ N/a=q ∧
      |frac a N-θ| ≤ closingPhaseCap cs.length D/t := by
  have hp : 0 < t := by linarith
  obtain ⟨valid,band⟩ := closing_band ht hd v b root wide
  have hv := valid_up v (Nat.sub_le a 1)
  have ha := vp hv
  have hu := energy_upper hp valid band
  have hnon : 0 ≤ energy t (a::cs) N :=
    (energy_bounds hp (by norm_num : (0:ℝ) ≤ 2) valid
      (band.imp fun _ h => h.2.1)).1
  have hmass := (le_div_iff₀ hp).mpr (near_mass_bound hp near)
  have e : (N:ℝ)/a-q-θ =
      energy t (a::cs) N-(mass cs a-(cs.length:ℝ)*θ) := by
    rw [root_energy hp valid (by simpa only [List.length_cons] using root),ratioSum,first_row_mass hv,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [sum]
  have hclose : |(N:ℝ)/a-q-θ| ≤ closingPhaseCap cs.length D/t := by
    rw [e]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hnon]
    apply (add_le_add hu hmass).trans
    unfold closingPhaseCap
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring_nf
    try rfl
  have hfloor : ⌊(N:ℝ)/a⌋ = (q:ℤ) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hclose
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hquot : N/a=q := by
    have he := frac_eq ha N
    have hf := frac_mem ha N
    have hh : ⌊(N:ℝ)/a⌋ = ((N/a:ℕ):ℤ) := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_natCast]
      constructor <;> linarith only [he,hf.1,hf.2]
    exact_mod_cast hh.symm.trans hfloor
  refine ⟨valid,band,hquot,?_⟩
  rw [frac_eq ha,hquot,show (q:ℝ)+frac a N-q-θ=frac a N-θ by ring] at hclose
  exact hclose

/-- Realize a whole quotient row at the prescribed integer endpoint.
The input row is written from the closing quotient down to the unit coin.
The free nested arguments can be targeted simultaneously. -/
theorem prescribed_admissible_row {qs : List ℕ} {m q N : ℕ} {t D θ φ : ℝ}
    (len : qs.length = m+1) (ht : 32 ≤ t) (hd : 0 ≤ D)
    (prefixWide : 2*(D+1) ≤ t) (closingWide : 2*closingRadius m (D+1) ≤ t)
    (root : t^(m+2) = N) (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8)
    (small : closingPhaseCap m (D+1)/t < 1/8)
    (sum : (qs.sum:ℝ)+q+((m:ℝ)+1)*θ = ((m:ℝ)+2)*t)
    (hq : ∀ u ∈ qs, |(u:ℝ)+θ-t| ≤ D) :
    ∃ cs a, cs.length = m ∧ quotientRow (a::cs) N = q::qs ∧ Valid (a::cs) N ∧
      All (Band t (closingRadius m (D+1))) (a::cs) N ∧
      Near θ t cs a ∧ nestedNear t φ cs a ∧
      |frac a N-θ| ≤ closingPhaseCap m (D+1)/t := by
  have hn : qs ≠ [] := by
    intro eq
    simp [eq] at len
  obtain ⟨cs,a,row,valid,band,near,nested⟩ :=
    prescribed_prefix ht hd prefixWide hθ hθ' hn hq
  have hlen : cs.length = m := by
    have hh := quotient_row_length cs a
    rw [row,len] at hh
    omega
  have hsum : (firstRow cs a:ℝ)+q+((cs.length:ℝ)+1)*θ = ((cs.length:ℝ)+2)*t := by
    rw [← quotient_row_sum cs a,row,hlen]
    exact sum
  obtain ⟨closed,closedBand,quot,phase⟩ :=
    finish_prescribed_prefix (by linarith : 2 ≤ t) (by linarith : 0 ≤ D+1)
      valid band near (by rwa [hlen]) (by rwa [hlen]) hsum hθ hθ' (by rwa [hlen])
  exact ⟨cs,a,hlen,by simp [quotientRow,quot,row],closed,by simpa only [hlen] using closedBand,
    near,nested,by simpa only [hlen] using phase⟩

end Coins
