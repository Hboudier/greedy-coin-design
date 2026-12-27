import CoinProof.ClosingNested
import CoinProof.ReducedAnalysis

noncomputable section
namespace Coins
open Finset

def adjacentWeight : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n =>
    (previousRatio cs a-(n:ℝ)/a-1)*P (frac a n)+adjacentWeight cs a

def nestedScore : List ℕ → ℕ → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a::d::cs, n =>
    periodicP (frac a n*((a:ℝ)/d))+nestedScore (d::cs) a

def nestedWeighted : List ℕ → ℕ → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a::d::cs, n =>
    frac a n*P (frac d a)+nestedWeighted (d::cs) a

theorem corr_constant_exact (t : ℝ) (cs : List ℕ) (n : ℕ) :
    (corrSeries t cs n).c = -phaseSum cs n/2 := by
  induction cs generalizing n with
  | nil => simp [corrSeries,phaseSum]
  | cons a cs ih =>
    rw [corrSeries,phase_cons]
    change (columnSeries t cs a n n).c+(corrSeries t cs a).c=_
    rw [column_constant,ih]
    ring

theorem corr_linear_exact {cs : List ℕ} {n : ℕ} (v : Valid cs n) (t : ℝ) :
    (corrSeries t cs n).l =
      -(adjacentWeight cs n+nestedScore cs n-nestedWeighted cs n)/2 := by
  induction cs generalizing n with
  | nil => simp [corrSeries,adjacentWeight,nestedScore,nestedWeighted]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    rw [corrSeries]
    change (columnSeries t cs a n n).l+(corrSeries t cs a).l=_
    rw [ih hv,adjacentWeight]
    cases cs with
    | nil =>
      rw [column_first]
      simp only [printedColumn,previousRatio,nestedScore,nestedWeighted,adjacentWeight]
      ring
    | cons d ds =>
      have hd := vp (valid_up hv.2.2 (Nat.sub_le d 1))
      have hc : (columnSeries t (d::ds) a n n).l =
          -(previousRatio (d::ds) a-(n:ℝ)/a-1)*P (frac a n)/2 -
          phaseDiff d a n/2 := by
        cases ds with
        | nil => rw [column_second]; rfl
        | cons e es => rw [column_subsequent]; rfl
      rw [hc,phase_difference_periodic hd ha,phaseBracket]
      -- unfold only the displayed nested-score head; leave the recursive sum untouched
      rw [nestedScore,nestedWeighted]
      simp only [periodicP,frac_periodic hd]
      ring

theorem energy_constant_exact (t : ℝ) (cs : List ℕ) (n : ℕ) :
    (energySeries t cs n).c=0 := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih => simp [energySeries,plusSeries,gapSeries,ih]

theorem energy_linear_exact (t : ℝ) (cs : List ℕ) (n : ℕ) :
    (energySeries t cs n).l=ratioSquaredDeviation t cs n/4 := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih =>
    simp only [energySeries,plusSeries,gapSeries,ratioSquaredDeviation,ih]
    ring

/-- Literal third-order objective used in the reduced-score calculation,
expressed by the same exact remainders as the kernel-checked objective. -/
theorem third_objective_exact {cs : List ℕ} {n : ℕ} (v : Valid cs n) (t : ℝ) :
    objective false t cs n =
      mainTerm t cs.length-phaseSum cs n/2+
        (ratioSquaredDeviation t cs n/4-adjacentWeight cs n/2+
          nestedWeighted cs n/2-nestedScore cs n/2)/t := by
  simp only [objective,Bool.false_eq_true,if_false,coefficients,plusSeries,
    corr_constant_exact,corr_linear_exact v,energy_constant_exact,energy_linear_exact]
  ring

theorem nestedScore_near {cs : List ℕ} {n : ℕ} {t φ : ℝ}
    (ht : 0 < t) (h : nestedNear t φ cs n) :
    |nestedScore cs n-((cs.length:ℝ)-1)*periodicP φ| ≤
      ((cs.length:ℝ)-1)/t ∨ cs=[] := by
  induction cs generalizing n with
  | nil => exact Or.inr rfl
  | cons a cs ih =>
    left
    cases cs with
    | nil => simp [nestedScore]
    | cons d ds =>
      obtain ⟨⟨z,hz⟩,hh⟩ := h
      have h₂ : |periodicP (frac a n*((a:ℝ)/d))-periodicP φ| ≤ 1/t := by
        have h₁ := periodicP_abs_sub (frac a n*((a:ℝ)/d)) (φ+z)
        rw [show frac a n*((a:ℝ)/d)-(φ+z)=frac a n*((a:ℝ)/d)-φ-z by ring] at h₁
        have he : periodicP (φ+(z:ℝ))=periodicP φ := by
          simp [periodicP,Int.fract_add_intCast]
        rw [he] at h₁
        exact h₁.trans hz
      have h₃ := (ih hh).resolve_right (by simp)
      rw [nestedScore,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [show periodicP (frac a n*((a:ℝ)/d))+nestedScore (d::ds) a-
          (((d::ds).length:ℝ)+1-1)*periodicP φ =
        (periodicP (frac a n*((a:ℝ)/d))-periodicP φ)+
        (nestedScore (d::ds) a-(((d::ds).length:ℝ)-1)*periodicP φ) by ring]
      apply (abs_add_le _ _).trans
      exact (add_le_add h₂ h₃).trans_eq (by ring)

/-- Uniform second-order approximation to the scaled sum excess. -/
theorem reduced_energy_error {cs : List ℕ} {n : ℕ} {t D : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (band : All (Band t D) cs n) :
    |t*energy t cs n-ratioSquaredDeviation t cs n/2| *t ≤
      4*((cs.length:ℝ)+1)*gapCap D := by
  let p := energySeries t cs n
  let K := ((cs.length:ℝ)+1)*gapCap D
  have hp : 0 < t := by linarith
  have fit : Fits t (energy t cs n/2) K p := energy_series_bound hp hd band
  have hK : 0 ≤ K := (abs_nonneg _).trans fit.2.2.1
  have eq : t*energy t cs n-ratioSquaredDeviation t cs n/2 =
      2*t*(energy t cs n/2-p.val t)+2*p.q/t := by
    dsimp only [p,Series3.val]
    rw [energy_constant_exact, energy_linear_exact]
    field_simp
    <;> ring
  rw [eq]
  calc
    _ ≤ (|2*t*(energy t cs n/2-p.val t)|+|2*p.q/t|)*t :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le
    _ = 2*(|energy t cs n/2-p.val t| *t^3)/t+2*|p.q| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t),abs_div,abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_pos hp]
      field_simp
      <;> ring
    _ ≤ 2*K/t+2*K := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fit.2.2.2 (by norm_num)) hp.le)
      (mul_le_mul_of_nonneg_left fit.2.2.1 (by norm_num))
    _ ≤ _ := by
      have hh := div_le_self (show 0 ≤ 2*K by positivity) ht
      dsimp [K] at hh ⊢
      linarith

/-- Squared center energy for the quotient row, with the unit-coin ratio
having no fractional shift. Entries are in descending coin order. -/
def quotientCenterEnergy (t θ : ℝ) : List ℕ → ℝ
  | [] => 0
  | [q] => ((q:ℝ)-t)^2
  | q::q'::qs => ((q:ℝ)+θ-t)^2+quotientCenterEnergy t θ (q'::qs)

theorem quotient_center_energy_error {cs : List ℕ} {n : ℕ} {t θ D δ : ℝ}
    (v : Valid cs n) (band : All (Band t D) cs n)
    (phase : ∀ i, |phases cs n i-θ| ≤ δ) :
    |ratioSquaredDeviation t cs n-quotientCenterEnergy t θ (quotientRow cs n)| ≤
      (cs.length:ℝ)*δ*(2*D+δ) := by
  induction cs generalizing n with
  | nil => simp [ratioSquaredDeviation,quotientRow,quotientCenterEnergy]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have hfrac : |frac a n-θ| ≤ δ := by
      simpa only [phases,Fin.cases_zero] using phase (0 : Fin (cs.length+1))
    have hrest := ih hv band.2 (fun i => by
      simpa only [phases,Fin.cases_succ] using phase i.succ)
    have hactual : |(n:ℝ)/a-t| ≤ D := band.1.2.2
    let x := (n:ℝ)/a-t
    let y := ((n/a:ℕ):ℝ)+θ-t
    have hxy : x-y=frac a n-θ := by
      dsimp [x,y]
      rw [frac_eq (vp hv)]
      ring
    have hy : |y| ≤ D+δ := by
      rw [show y = x-(x-y) by ring]
      exact (abs_sub _ _).trans (add_le_add hactual (by rwa [hxy]))
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hfrac
    have hstep : |x^2-y^2| ≤ δ*(2*D+δ) := by
      rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul,hxy]
      exact mul_le_mul hfrac
        ((abs_add_le _ _).trans (by linarith only [hactual,hy]))
        (abs_nonneg _) hδ
    have he : quotientCenterEnergy t θ (quotientRow (a::cs) n) =
        y^2+quotientCenterEnergy t θ (quotientRow cs a) := by
      cases cs <;> rfl
    rw [he,ratioSquaredDeviation,List.length_cons,Nat.cast_add,Nat.cast_one]
    change |x^2+ratioSquaredDeviation t cs a-(y^2+_)| ≤ _
    rw [show x^2+ratioSquaredDeviation t cs a-(y^2+quotientCenterEnergy t θ (quotientRow cs a)) =
      (x^2-y^2)+(ratioSquaredDeviation t cs a-quotientCenterEnergy t θ (quotientRow cs a)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hstep hrest).trans_eq (by ring))

private theorem P_phase_lipschitz {f θ : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) : |P f-P θ| ≤ |f-θ| := by
  rw [show P f-P θ=(f-θ)*(1-f-θ) by unfold P; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem adjacent_weight_error {cs : List ℕ} {n : ℕ} {t θ D δ : ℝ}
    (v : Valid cs n) (band : All (Band t D) cs n) (hd : 0 ≤ D)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (phase : ∀ i, |phases cs n i-θ| ≤ δ) :
    |adjacentWeight cs n-
      (((quotientRow cs n).getLastD 0:ℝ)-previousRatio cs n-(cs.length:ℝ))*P θ| ≤
      (cs.length:ℝ)*(2*D+1)*δ := by
  induction cs generalizing n with
  | nil => simp [adjacentWeight,quotientRow,previousRatio]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have hfrac : |frac a n-θ| ≤ δ := by
      simpa only [phases,Fin.cases_zero] using phase (0 : Fin (cs.length+1))
    have hrest := ih hv band.2 (fun i => by
      simpa only [phases,Fin.cases_succ] using phase i.succ)
    have hprev : |previousRatio cs a-t| ≤ D := by
      cases cs with
      | nil => exact band.2.2.2
      | cons d ds => exact band.2.1.2.2
    have htop : |(n:ℝ)/a-t| ≤ D := band.1.2.2
    have hc : |previousRatio cs a-(n:ℝ)/a-1| ≤ 2*D+1 := by
      rw [show previousRatio cs a-(n:ℝ)/a-1 = (previousRatio cs a-t)-((n:ℝ)/a-t)-1 by ring]
      have h := (abs_sub _ _).trans (add_le_add hprev htop)
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [h])
    have hf := frac_mem (vp hv) n
    have hp := (P_phase_lipschitz hf.1 hf.2.le hθ hθ').trans hfrac
    have hstep : |(previousRatio cs a-(n:ℝ)/a-1)*(P (frac a n)-P θ)| ≤ (2*D+1)*δ := by
      rw [abs_mul]
      exact mul_le_mul hc hp (abs_nonneg _) (by linarith)
    have hlast : (quotientRow (a::cs) n).getLastD 0=(quotientRow cs a).getLastD 0 := by
      cases cs <;> rfl
    rw [adjacentWeight,hlast,previousRatio,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show (previousRatio cs a-(n:ℝ)/a-1)*P (frac a n)+adjacentWeight cs a-
        (((quotientRow cs a).getLastD 0:ℝ)-(n:ℝ)/a-((cs.length:ℝ)+1))*P θ =
      (previousRatio cs a-(n:ℝ)/a-1)*(P (frac a n)-P θ)+
        (adjacentWeight cs a-
          (((quotientRow cs a).getLastD 0:ℝ)-previousRatio cs a-(cs.length:ℝ))*P θ) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hstep hrest).trans_eq (by ring))

theorem nested_weight_error {cs : List ℕ} {n : ℕ} {θ δ : ℝ}
    (v : Valid cs n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (phase : ∀ i, |phases cs n i-θ| ≤ δ) (hne : cs ≠ []) :
    |nestedWeighted cs n-((cs.length:ℝ)-1)*θ*P θ| ≤ 2*((cs.length:ℝ)-1)*δ := by
  induction cs generalizing n with
  | nil => contradiction
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have hfrac : |frac a n-θ| ≤ δ := by
      simpa only [phases,Fin.cases_zero] using phase (0 : Fin (cs.length+1))
    cases cs with
    | nil => simp [nestedWeighted]
    | cons d ds =>
      have hphase : ∀ i, |phases (d::ds) a i-θ| ≤ δ := fun i => by
        simpa only [phases,Fin.cases_succ] using phase i.succ
      have hrest := ih hv hphase (by simp)
      have hdfrac : |frac d a-θ| ≤ δ := by
        simpa only [phases,Fin.cases_zero] using hphase (0 : Fin (ds.length+1))
      have hf := frac_mem (vp hv) n
      have hf' := frac_mem (vp (valid_up hv.2.2 (Nat.sub_le d 1))) a
      have hp := (P_phase_lipschitz hf'.1 hf'.2.le hθ hθ').trans hdfrac
      have hP : |P θ| ≤ 1 := by
        have h := mul_nonneg hθ (sub_nonneg.mpr hθ')
        unfold P
        rw [abs_of_nonneg h]
        nlinarith only [sq_nonneg θ,hθ']
      have hstep : |frac a n*P (frac d a)-θ*P θ| ≤ 2*δ := by
        rw [show frac a n*P (frac d a)-θ*P θ =
          frac a n*(P (frac d a)-P θ)+(frac a n-θ)*P θ by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg hf.1]
        linarith only [mul_le_mul hf.2.le hp (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
          mul_le_mul hfrac hP (abs_nonneg _) ((abs_nonneg _).trans hfrac)]
      rw [nestedWeighted,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [show frac a n*P (frac d a)+nestedWeighted (d::ds) a-
          (((d::ds).length:ℝ)+1-1)*θ*P θ =
        (frac a n*P (frac d a)-θ*P θ)+
          (nestedWeighted (d::ds) a-(((d::ds).length:ℝ)-1)*θ*P θ) by ring]
      exact (abs_add_le _ _).trans ((add_le_add hstep hrest).trans_eq (by ring))

/-- Uniform error in the actual greedy cost after subtracting the reduced
objective, the phase variance and the nested score deficit. This estimate
is valid uniformly on the fixed ratio band for every admissible system
whose digit sum gives the indicated phase center. -/
theorem reduced_actual_cost {cs : List ℕ} {a N q : ℕ} {qs : List ℕ} {t θ D δ : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ D) (v : Valid (a::cs) N)
    (band : All (Band t D) (a::cs) N) (root : t^((a::cs).length+1) = N)
    (row : quotientRow (a::cs) N = q::qs)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (phase : ∀ i, |phases (a::cs) N i-θ| ≤ δ)
    (sum : (qs.sum:ℝ)+q+((a::cs).length:ℝ)*θ = (((a::cs).length:ℝ)+1)*t) :
    let m := (a::cs).length
    let E := quotientCenterEnergy t θ (q::qs)
    let S := t*(m:ℝ)*θ+E/2-θ*((q:ℝ)+θ-t)
    let G := phaseMaximum ((m:ℝ)-1) S
    let V := mainTerm t m-(m:ℝ)*P θ/2
    let C₀ := (((q::qs).getLastD 0:ℝ)-((q:ℝ)+θ)-(m:ℝ))*P θ
    let J := θ*E/2-C₀/2+((m:ℝ)-1)*θ*P θ/2-G/2
    |t*(mean (a::cs) N-V)-J-t/2*(∑ i, (phases (a::cs) N i-θ)^2)-
        (G-nestedScore (a::cs) N)/2| ≤
      (2*seriesError D m+2*((m:ℝ)+1)*gapCap D)/t +
      (m:ℝ)*δ*(2*D+δ)/2 + ((m:ℝ)*(2*D+1)+1)*δ/2 + ((m:ℝ)-1)*δ := by
  dsimp only
  let m := (a::cs).length
  let E := quotientCenterEnergy t θ (q::qs)
  let S := t*(m:ℝ)*θ+E/2-θ*((q:ℝ)+θ-t)
  let G := phaseMaximum ((m:ℝ)-1) S
  let V := mainTerm t m-(m:ℝ)*P θ/2
  let C₀ := (((q::qs).getLastD 0:ℝ)-((q:ℝ)+θ)-(m:ℝ))*P θ
  let J := θ*E/2-C₀/2+((m:ℝ)-1)*θ*P θ/2-G/2
  let X := ratioSquaredDeviation t (a::cs) N
  let C := adjacentWeight (a::cs) N
  let B := nestedWeighted (a::cs) N
  let W := nestedScore (a::cs) N
  let Q := objective false t (a::cs) N
  let z := energy t (a::cs) N
  let f := phases (a::cs) N
  change |t*(mean (a::cs) N-V)-J-t/2*(∑ i, (f i-θ)^2)-(G-W)/2| ≤ _
  have hp : 0 < t := by linarith
  have hfrac : |frac a N-θ| ≤ δ := by
    simpa only [phases,Fin.cases_zero] using phase (0 : Fin (cs.length+1))
  have hrowSum : firstRow (a::cs) N=q+qs.sum := by
    rw [← quotient_row_sum,row,List.sum_cons]
  have hmass : ∑ i, (f i-θ) = z := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change mass (a::cs) N-(m:ℝ)*θ=z
    rw [show z = ratioSum (a::cs) N-(m+1:ℝ)*t from root_energy hp v root,
      first_row_mass v,hrowSum]
    push_cast at sum ⊢
    dsimp only [m]
    linarith only [sum]
  have hQ : Q=V+(m:ℝ)*P θ/2-(∑ j,P (f j))/2+(X/4-C/2+B/2-W/2)/t := by
    rw [show Q = objective false t (a::cs) N from rfl,third_objective_exact v]
    dsimp [V,m,f,X,C,B,W,phaseSum]
    ring
  have eq := reduced_identity_general ((m:ℝ)-1) t θ z E X C C₀ B V Q J G W f
    hmass hp.ne' hQ rfl
  have hx : |X-E| ≤ (m:ℝ)*δ*(2*D+δ) := by
    have hh := quotient_center_energy_error v band phase
    rw [row] at hh
    exact hh
  have hz : |t*z-E/2| ≤ 4*((m:ℝ)+1)*gapCap D/t+(m:ℝ)*δ*(2*D+δ)/2 := by
    have hh := (le_div_iff₀ hp).mpr (reduced_energy_error ht hd band)
    rw [show t*z-E/2=(t*z-X/2)+(X-E)/2 by ring]
    exact (abs_add_le _ _).trans (add_le_add hh (by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right hx (by norm_num)))
  have hB : |B-((m:ℝ)-1)*θ*P θ| ≤ 2*((m:ℝ)-1)*δ :=
    nested_weight_error v hθ hθ' phase (by simp)
  have hc : |C₀-C| ≤ ((m:ℝ)*(2*D+1)+1)*δ := by
    have hh := adjacent_weight_error v band hd hθ hθ' phase
    rw [row,previousRatio] at hh
    have hquot : N/a=q := by
      have hh := congrArg List.head? row
      simpa [quotientRow] using hh
    have ha : 0 < (a:ℝ) := by
      exact_mod_cast (show 0 < a by have := v.1; omega)
    rw [frac_eq ha,hquot] at hh
    have hP : |P θ| ≤ 1 := by
      unfold P
      rw [abs_of_nonneg (mul_nonneg hθ (sub_nonneg.mpr hθ'))]
      nlinarith only [sq_nonneg θ,hθ']
    let Y := (((q::qs).getLastD 0:ℝ)-((q:ℝ)+frac a N)-(m:ℝ))*P θ
    have hij : |C₀-Y| ≤ δ := by
      rw [show C₀-Y=(frac a N-θ)*P θ by dsimp [C₀,Y]; ring,abs_mul]
      exact (mul_le_mul hfrac hP (abs_nonneg _) ((abs_nonneg _).trans hfrac)).trans_eq (mul_one _)
    rw [show C₀-C=(C₀-Y)-(C-Y) by ring]
    exact (abs_sub _ _).trans ((add_le_add hij hh).trans_eq (by ring))
  have cost := uniform_objective_bound false ht hd v band root
  have cost' : |t*(mean (a::cs) N-Q)| ≤ 2*seriesError D m/t := by
    rw [abs_mul,abs_of_pos hp,mul_comm]
    have hc := mul_le_mul_of_nonneg_right cost hp.le
    change |mean (a::cs) N-Q| *t ≤ (2*seriesError D m/t^2)*t at hc
    convert hc using 1
    field_simp
  have hlin : |(1-2*θ)*(t*z-E/2)| ≤ |t*z-E/2| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have errEq : t*(mean (a::cs) N-V)-J-t/2*(∑ i, (f i-θ)^2)-(G-W)/2 =
      t*(mean (a::cs) N-Q)+(X-E)/4-(1-2*θ)*(t*z-E/2)/2+
        (C₀-C)/2+(B-((m:ℝ)-1)*θ*P θ)/2 := by linarith only [eq]
  rw [errEq]
  have h₁ := abs_add_le (t*(mean (a::cs) N-Q)) ((X-E)/4)
  have h₂ := abs_sub (t*(mean (a::cs) N-Q)+(X-E)/4) ((1-2*θ)*(t*z-E/2)/2)
  have h₃ := abs_add_le (t*(mean (a::cs) N-Q)+(X-E)/4-(1-2*θ)*(t*z-E/2)/2) ((C₀-C)/2)
  have h₄ := abs_add_le (t*(mean (a::cs) N-Q)+(X-E)/4-(1-2*θ)*(t*z-E/2)/2+(C₀-C)/2)
    ((B-((m:ℝ)-1)*θ*P θ)/2)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<4)] at h₁ h₂ h₃ h₄
  change _ ≤ (2*seriesError D m+2*((m:ℝ)+1)*gapCap D)/t +
    (m:ℝ)*δ*(2*D+δ)/2+((m:ℝ)*(2*D+1)+1)*δ/2+((m:ℝ)-1)*δ
  rw [add_div, show 2*((m:ℝ)+1)*gapCap D/t = (4*((m:ℝ)+1)*gapCap D/t)/2 by ring]
  linarith only [h₁,h₂,h₃,h₄,cost',hx,hlin.trans hz,hc,hB]

end Coins
