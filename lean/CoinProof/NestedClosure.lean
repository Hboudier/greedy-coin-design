import CoinProof.ReducedObjective

noncomputable section
namespace Coins

/-- The nested sum modulo one, with all error terms displayed. The bottom
remainder is the integral contribution of the j=2 term in the paper. -/
theorem nested_sum_congruence {cs : List ℕ} {n : ℕ} {t θ D δ z E y ε : ℝ}
    (v : Valid cs n) (b : All (fun x => |x-t| ≤ D) cs n) (hd : 0 ≤ D)
    (p : ∀ i, |phases cs n i-θ| ≤ δ)
    (hm : mass cs n=(cs.length:ℝ)*θ+z)
    (hs : ratioSum cs n=((cs.length:ℝ)+1)*t+z)
    (hl : previousRatio cs n=t+y+ε) :
    ∃ I : ℤ, |nestedMass cs n-(t*(cs.length:ℝ)*θ+E/2-θ*y)-I| ≤
      |t*z-E/2| + |θ| * |z-ε| + (cs.length:ℝ)*δ*D := by
  refine ⟨-(bottomRemainder cs n:ℤ),?_⟩
  have hh := nested_sum_identity v t
  have hb := lag_drift_bound b hd p
  push_cast
  have he : nestedMass cs n-(t*(cs.length:ℝ)*θ+E/2-θ*y)-
      (-(bottomRemainder cs n:ℝ)) =
      (t*z-E/2)+θ*(z-ε)+
        (lagDrift t cs n-θ*(ratioSum cs n-previousRatio cs n-(cs.length:ℝ)*t)) := by
    rw [hs,hl]
    rw [hm] at hh
    linarith only [hh]
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hb
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul])

/-- If all free nested arguments have been prescribed and the total has
the correct congruence, the forced last argument is close to the same
phase. This includes the case with no free arguments. -/
theorem forced_nested_phase {w S φ δ E : ℝ} {free : List ℝ}
    (hS : ∃ I : ℤ, |w+free.sum-S-I| ≤ δ)
    (hφ : ∃ J : ℤ, ((free.length:ℝ)+1)*φ=S+J)
    (hf : ∃ K : ℤ, |free.sum-(free.length:ℝ)*φ-K| ≤ E) :
    ∃ L : ℤ, |w-φ-L| ≤ δ+E := by
  obtain ⟨I,hI⟩ := hS
  obtain ⟨J,hJ⟩ := hφ
  obtain ⟨K,hK⟩ := hf
  refine ⟨I-K-J,?_⟩
  push_cast
  rw [show w-φ-((I:ℝ)-K-J) =
    (w+free.sum-S-I)-(free.sum-(free.length:ℝ)*φ-K) by linarith only [hJ]]
  exact (abs_sub _ _).trans (add_le_add hI hK)

theorem free_nested_sum {free : List ℝ} {φ δ : ℝ}
    (h : ∀ u∈free, ∃ z : ℤ, |u-φ-z| ≤ δ) :
    ∃ K : ℤ, |free.sum-(free.length:ℝ)*φ-K| ≤ (free.length:ℝ)*δ := by
  induction free with
  | nil => exact ⟨0,by simp⟩
  | cons u free ih =>
    obtain ⟨z,hz⟩ := h u (by simp)
    obtain ⟨K,hK⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨z+K,?_⟩
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Int.cast_add]
    rw [show u+free.sum-((free.length:ℝ)+1)*φ-((z:ℝ)+K) =
      (u-φ-z)+(free.sum-(free.length:ℝ)*φ-K) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hz hK).trans_eq (by ring))

/-- The free nested arguments constructed in an integer prefix have a
total congruent to their common target, up to the sum of their errors. -/
theorem nested_mass_near_sum {cs : List ℕ} {a : ℕ} {t φ : ℝ}
    (hne : cs ≠ []) (h : nestedNear t φ cs a) :
    ∃ K : ℤ, |nestedMass cs a-((cs.length:ℝ)-1)*φ-K| ≤ ((cs.length:ℝ)-1)/t := by
  induction cs generalizing a with
  | nil => contradiction
  | cons d cs ih =>
    cases cs with
    | nil => exact ⟨0, by simp [nestedMass]⟩
    | cons e es =>
      obtain ⟨⟨z,hz⟩,hrest⟩ := h
      obtain ⟨K,hK⟩ := ih (by simp) hrest
      refine ⟨z+K,?_⟩
      simp only [nestedMass,List.length_cons,Nat.cast_add,Nat.cast_one,Int.cast_add] at hK ⊢
      change |frac d a*((d:ℝ)/e)+nestedMass (e::es) d-
        (((es.length:ℝ)+1)+1-1)*φ-((z:ℝ)+K)| ≤ (((es.length:ℝ)+1)+1-1)/t
      change |nestedMass (e::es) d-((es.length:ℝ)+1-1)*φ-K| ≤ ((es.length:ℝ)+1-1)/t at hK
      rw [show frac d a*((d:ℝ)/e)+nestedMass (e::es) d-
        (((es.length:ℝ)+1)+1-1)*φ-((z:ℝ)+K) =
        (frac d a*((d:ℝ)/e)-φ-z)+(nestedMass (e::es) d-((es.length:ℝ)+1-1)*φ-K)
        by ring]
      exact (abs_add_le _ _).trans ((add_le_add hz hK).trans_eq (by ring))

/-- The full nested score of a closed prefix is near its target score
once the congruence for the actual total nested mass has been bounded. -/
theorem closed_nested_score {cs : List ℕ} {a N : ℕ} {t S φ δ : ℝ}
    (ht : 0 < t) (hne : cs ≠ []) (hfree : nestedNear t φ cs a)
    (hS : ∃ I : ℤ, |nestedMass (a::cs) N-S-I| ≤ δ)
    (hφ : ∃ J : ℤ, (cs.length:ℝ)*φ=S+J) :
    |nestedScore (a::cs) N-(cs.length:ℝ)*periodicP φ| ≤
      δ+2*((cs.length:ℝ)-1)/t := by
  cases cs with
  | nil => contradiction
  | cons d ds =>
    let w := frac a N*((a:ℝ)/d)
    obtain ⟨I,hI⟩ := hS
    obtain ⟨J,hJ⟩ := hφ
    obtain ⟨K,hK⟩ := nested_mass_near_sum hne hfree
    change |w+nestedMass (d::ds) a-S-I| ≤ δ at hI
    let L : ℤ := I-K-J
    have hl : |w-φ-L| ≤ δ+((List.length (d::ds):ℝ)-1)/t := by
      unfold L
      push_cast
      rw [show w-φ-((I:ℝ)-K-J) =
        (w+nestedMass (d::ds) a-S-I)-(nestedMass (d::ds) a-(List.length (d::ds):ℝ)*φ+φ-K)
        by linarith only [hJ]]
      have hK' : |nestedMass (d::ds) a-(List.length (d::ds):ℝ)*φ+φ-K| ≤
          ((List.length (d::ds):ℝ)-1)/t := by
        convert hK using 2 <;> ring
      exact (abs_sub _ _).trans (add_le_add hI hK')
    have hlip := periodicP_abs_sub w (φ+L)
    have hperiod : periodicP (φ+(L:ℝ))=periodicP φ := by
      simp [periodicP,Int.fract_add_intCast]
    rw [hperiod,show w-(φ+(L:ℝ))=w-φ-L by ring] at hlip
    have hrest := (nestedScore_near ht hfree).resolve_right hne
    change |periodicP w+nestedScore (d::ds) a-(List.length (d::ds):ℝ)*periodicP φ| ≤ _
    rw [show periodicP w+nestedScore (d::ds) a-(List.length (d::ds):ℝ)*periodicP φ =
      (periodicP w-periodicP φ)+(nestedScore (d::ds) a-((List.length (d::ds):ℝ)-1)*periodicP φ)
      by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hlip.trans hl) hrest).trans_eq (by ring))

private theorem near_phases {cs : List ℕ} {a : ℕ} {t θ δ : ℝ}
    (ht : 0 < t) (hδ : 2/t ≤ δ) (near : Near θ t cs a) :
    ∀ i, |phases cs a i-θ| ≤ δ := by
  induction cs generalizing a with
  | nil => intro i; exact Fin.elim0 i
  | cons d cs ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [phases,Fin.cases_zero] using ((le_div_iff₀ ht).mpr near.1).trans hδ
    · simpa only [phases,Fin.cases_succ] using ih near.2 j

/-- Uniform congruence for the true nested arguments and the nominal
argument computed from an integer quotient row. -/
theorem reduced_nested_congruence {cs : List ℕ} {a N q : ℕ} {qs : List ℕ}
    {t θ D δ : ℝ} (ht : 1 ≤ t) (hd : 0 ≤ D) (v : Valid (a::cs) N)
    (band : All (Band t D) (a::cs) N) (root : t^((a::cs).length+1) = N)
    (row : quotientRow (a::cs) N = q::qs)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (phase : ∀ i, |phases (a::cs) N i-θ| ≤ δ)
    (sum : (qs.sum:ℝ)+q+((a::cs).length:ℝ)*θ = (((a::cs).length:ℝ)+1)*t) :
    let m := (a::cs).length
    let E := quotientCenterEnergy t θ (q::qs)
    let S := t*(m:ℝ)*θ+E/2-θ*((q:ℝ)+θ-t)
    ∃ I : ℤ, |nestedMass (a::cs) N-S-I| ≤
      4*((m:ℝ)+1)*gapCap D/t+(m:ℝ)*δ*(2*D+δ)/2+
        ((m:ℝ)+1)*2*D^2/t+δ+(m:ℝ)*δ*D := by
  dsimp only
  let m := (a::cs).length
  let E := quotientCenterEnergy t θ (q::qs)
  let z := energy t (a::cs) N
  let y := (q:ℝ)+θ-t
  let ε := frac a N-θ
  have hp : 0 < t := by linarith
  have hz : z = ratioSum (a::cs) N-((m:ℝ)+1)*t := by
    change energy t (a::cs) N = _
    exact root_energy hp v root
  have hqsum : firstRow (a::cs) N = q+qs.sum := by
    rw [← quotient_row_sum,row,List.sum_cons]
  have hmass : mass (a::cs) N=(m:ℝ)*θ+z := by
    rw [hz,first_row_mass v,hqsum,Nat.cast_add]
    linarith only [sum]
  have hratio : ratioSum (a::cs) N=((m:ℝ)+1)*t+z := by rw [hz]; ring
  have hquot : N/a=q := by
    have hh := congrArg List.head? row
    simpa [quotientRow] using hh
  have hprev : previousRatio (a::cs) N=t+y+ε := by
    have ha : 0 < (a:ℝ) := by
      exact_mod_cast (show 0 < a by have := v.1; omega)
    rw [previousRatio,frac_eq ha,hquot]
    dsimp [y,ε]
    ring
  have heps : |ε| ≤ δ := by
    simpa only [ε,phases,Fin.cases_zero] using phase (0 : Fin (cs.length+1))
  have hcenter := quotient_center_energy_error v band phase
  rw [row] at hcenter
  have herr : |t*z-E/2| ≤ 4*((m:ℝ)+1)*gapCap D/t+(m:ℝ)*δ*(2*D+δ)/2 := by
    rw [show t*z-E/2=(t*z-ratioSquaredDeviation t (a::cs) N/2)+
      (ratioSquaredDeviation t (a::cs) N-E)/2 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add ((le_div_iff₀ hp).mpr (reduced_energy_error ht hd band))
      (div_le_div_of_nonneg_right hcenter (by norm_num))
  have hnon : 0 ≤ z := (energy_bounds hp (by norm_num : (0:ℝ) ≤ 2) v
    (band.imp fun _ h => h.2.1)).1
  have hup : z ≤ ((m:ℝ)+1)*2*D^2/t := by
    convert energy_upper hp v band using 1
    dsimp only [m]
    ring
  have hze : |z-ε| ≤ ((m:ℝ)+1)*2*D^2/t+δ :=
    (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hnon]) heps)
  obtain ⟨I,hI⟩ := nested_sum_congruence v (band.imp fun _ h => h.2.2)
    hd phase hmass hratio hprev (E := E)
  refine ⟨I,hI.trans ?_⟩
  have hθabs : |θ| ≤ 1 := by rw [abs_of_nonneg hθ]; exact hθ'
  have hh := mul_le_mul hθabs hze (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  change _ ≤ 4*((m:ℝ)+1)*gapCap D/t+(m:ℝ)*δ*(2*D+δ)/2+((m:ℝ)+1)*2*D^2/t+δ+(m:ℝ)*δ*D
  linarith only [herr,hh]

private def nestedArguments : (cs : List ℕ) → ℕ → Fin (cs.length-1) → ℝ
  | [], _ => Fin.elim0
  | [_], _ => Fin.elim0
  | a::d::cs, n => Fin.cases (frac a n*((a:ℝ)/d)) (nestedArguments (d::cs) a)

private theorem nested_arguments_mass (cs : List ℕ) (n : ℕ) :
    ∑ i,nestedArguments cs n i = nestedMass cs n := by
  induction cs generalizing n with
  | nil => simp [nestedMass]
  | cons a cs ih =>
    cases cs with
    | nil => simp [nestedMass]
    | cons d ds =>
      change (∑ i : Fin (ds.length+1), nestedArguments (a::d::ds) n i) = _
      rw [Fin.sum_univ_succ]
      simp only [nestedArguments,Fin.cases_zero,Fin.cases_succ,nestedMass]
      rw [← ih]
      rfl

private theorem nested_arguments_score (cs : List ℕ) (n : ℕ) :
    ∑ i,periodicP (nestedArguments cs n i) = nestedScore cs n := by
  induction cs generalizing n with
  | nil => simp [nestedScore]
  | cons a cs ih =>
    cases cs with
    | nil => simp [nestedScore]
    | cons d ds =>
      change (∑ i : Fin (ds.length+1), periodicP (nestedArguments (a::d::ds) n i)) = _
      rw [Fin.sum_univ_succ]
      simp only [nestedArguments,Fin.cases_zero,Fin.cases_succ,nestedScore]
      rw [← ih]
      rfl

theorem actual_nested_phase_upper {cs : List ℕ} {n : ℕ} {S η : ℝ} (h : 2 ≤ cs.length)
    (congruence : ∃ I : ℤ, |nestedMass cs n-S-I| ≤ η) :
    nestedScore cs n ≤ phaseMaximum ((cs.length:ℝ)-1) S+η/((cs.length:ℝ)-1) := by
  have pos : 0 < cs.length-1 := by omega
  have hh := nested_phase_upper pos (nestedArguments cs n) S η
    (by simpa only [nested_arguments_mass] using congruence)
  rw [nested_arguments_score,Nat.cast_sub (by omega),Nat.cast_one] at hh
  exact hh

/-- At every prescribed first-row pattern with bounded centers and an
interior phase, an admissible integer system attains the nominal nested
maximum up to a uniform reciprocal-scale error. -/
theorem prescribed_nested_maximum {qs : List ℕ} {m q N : ℕ} {t D θ : ℝ}
    (hm : 0 < m) (len : qs.length = m+1) (ht : 32 ≤ t) (hd : 0 ≤ D)
    (prefixWide : 2*(D+1) ≤ t) (closingWide : 2*closingRadius m (D+1) ≤ t)
    (root : t^(m+2) = N) (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8)
    (small : closingPhaseCap m (D+1)/t < 1/8)
    (sum : (qs.sum:ℝ)+q+((m:ℝ)+1)*θ = ((m:ℝ)+2)*t)
    (hq : ∀ u ∈ qs, |(u:ℝ)+θ-t| ≤ D) :
    let R := closingRadius m (D+1)
    let δ := (closingPhaseCap m (D+1)+2)/t
    let E := quotientCenterEnergy t θ (q::qs)
    let S := t*((m:ℝ)+1)*θ+E/2-θ*((q:ℝ)+θ-t)
    ∃ cs : List ℕ, cs.length = m+1 ∧ Valid cs N ∧ quotientRow cs N = q::qs ∧
      All (Band t R) cs N ∧ (∀ i, |phases cs N i-θ| ≤ δ) ∧
      |nestedScore cs N-phaseMaximum m S| ≤
        4*((m:ℝ)+2)*gapCap R/t + ((m:ℝ)+1)*δ*(2*R+δ)/2 +
        ((m:ℝ)+2)*2*R^2/t + δ + ((m:ℝ)+1)*δ*R +
        2*((m:ℝ)-1)/t := by
  dsimp only
  let R := closingRadius m (D+1)
  let δ := (closingPhaseCap m (D+1)+2)/t
  let E := quotientCenterEnergy t θ (q::qs)
  let S := t*((m:ℝ)+1)*θ+E/2-θ*((q:ℝ)+θ-t)
  obtain ⟨φ,hφ,hmax,_⟩ := periodic_phase_attain hm S
  obtain ⟨cs,a,hlen,row,valid,band,near,nested,last⟩ :=
    prescribed_admissible_row len ht hd prefixWide closingWide root hθ hθ' small sum hq
      (φ := φ)
  have hp : 0 < t := by linarith
  have hR : 0 ≤ R := (show 0 ≤ D+1 by linarith).trans (closing_radius_ge (by linarith))
  have hl : (a::cs).length = m+1 := by simp [hlen]
  have hδ₁ : closingPhaseCap m (D+1)/t ≤ δ := by
    dsimp [δ]
    gcongr
    norm_num
  have hcap : 0 ≤ closingPhaseCap m (D+1)/t := (abs_nonneg _).trans last
  have hδ₂ : 2/t ≤ δ := by
    dsimp [δ]
    rw [add_div]
    linarith only [hcap]
  have hall : ∀ i, |phases (a::cs) N i-θ| ≤ δ := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [phases,Fin.cases_zero] using last.trans hδ₁
    · simpa only [phases,Fin.cases_succ] using near_phases hp hδ₂ near j
  have hsum : (qs.sum:ℝ)+q+((a::cs).length:ℝ)*θ = (((a::cs).length:ℝ)+1)*t := by
    rw [hl,Nat.cast_add,Nat.cast_one]
    convert sum using 1 <;> ring
  have hroot : t^((a::cs).length+1) = N := by rwa [hl]
  have hc := reduced_nested_congruence (by linarith : 1 ≤ t) hR valid band hroot
    row (by linarith : 0 ≤ θ) (by linarith : θ ≤ 1) hall hsum
  simp only [hl,Nat.cast_add,Nat.cast_one] at hc
  rw [show (m:ℝ)+1+1 = m+2 by ring] at hc
  have hne : cs ≠ [] := by
    intro e
    simp [e] at hlen
    omega
  have score := closed_nested_score hp hne nested hc (by rwa [hlen])
  rw [hlen] at score
  change (m:ℝ)*periodicP φ = phaseMaximum m S at hmax
  rw [hmax] at score
  refine ⟨a::cs,hl,valid,row,band,hall,?_⟩
  exact score

end Coins
