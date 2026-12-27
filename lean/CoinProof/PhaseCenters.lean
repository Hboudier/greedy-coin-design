import CoinProof.RowRounding
import CoinProof.Audit

noncomputable section
namespace Coins

def rowPhase (t : ℝ) (cs : List ℕ) (n : ℕ) :=
  (((cs.length:ℝ)+1)*t-firstRow cs n)/(cs.length:ℝ)

def phaseRadius (m : ℕ) (t : ℝ) :=
  Real.sqrt (2*phaseBudget m t)+4*phaseBudget m t

theorem individual_phase_bound {cs : List ℕ} {n : ℕ} {t : ℝ}
    (hm : 2 ≤ cs.length) (hn : cs.length+1 ≤ n) (ht : threshold cs.length ≤ t)
    (root : t^(cs.length+1) = n) (opt : Optimal n (cs.length+1) cs)
    (i : Fin cs.length) :
    |phases cs n i-rowPhase t cs n| ≤ phaseRadius cs.length t := by
  obtain ⟨hz,hu,hv,_⟩ := optimizer_phase hm hn ht root opt
  have hp : 0 < t := by linarith [(max_le_iff.mp ht).1]
  have h2 : (2:ℝ) ≤ cs.length := by exact_mod_cast hm
  have hm' : (0:ℝ) < cs.length := by linarith
  have hi : (phases cs n i-mass cs n/(cs.length:ℝ))^2 ≤ 2*phaseBudget cs.length t := by
    apply le_trans _ hv
    exact Finset.single_le_sum (f := fun j => (phases cs n j-mass cs n/(cs.length:ℝ))^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_sq_eq_abs] at h
  have he : phases cs n i-rowPhase t cs n =
      (phases cs n i-mass cs n/(cs.length:ℝ))+energy t cs n/(cs.length:ℝ) := by
    rw [rowPhase,root_energy hp opt.1 root,first_row_mass opt.1]
    ring
  rw [he,phaseRadius]
  apply (abs_add_le _ _).trans
  apply add_le_add h
  rw [abs_of_nonneg (div_nonneg hz hm'.le)]
  exact (div_le_self hz (by linarith : (1:ℝ) ≤ cs.length)).trans hu

theorem row_mass_control {cs : List ℕ} {n : ℕ} {θ δ : ℝ}
    (h : ∀ i, |phases cs n i-θ| ≤ δ) :
    |mass cs n-(cs.length:ℝ)*θ| ≤ (cs.length:ℝ)*δ := by
  induction cs generalizing n with
  | nil => simp [mass]
  | cons a cs ih =>
    have head : |frac a n-θ| ≤ δ := by simpa [phases] using h (0 : Fin (cs.length+1))
    have tail := ih (n := a) (fun i => by simpa [phases] using h i.succ)
    rw [mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      show frac a n+mass cs a-((cs.length:ℝ)+1)*θ =
        (frac a n-θ)+(mass cs a-(cs.length:ℝ)*θ) by ring]
    apply (abs_add_le _ _).trans
    linarith only [head,tail]

/-- Sum of integer quotients in the prefix ending at cs[i], translated
by j equal phases and by the reference root for the j+1 ratios. -/
def rowShift (cs : List ℕ) (i j : ℕ) (t θ : ℝ) :=
  (firstRow (cs.drop (i+1)) (cs[i]?.getD 1):ℝ)+(j:ℝ)*θ-((j:ℝ)+1)*t

theorem prefix_phase_control {cs : List ℕ} {n : ℕ} {t θ δ : ℝ} (v : Valid cs n)
    (p : ∀ i, |phases cs n i-θ| ≤ δ) (i j : ℕ) (h : i+j+1 = cs.length) :
    |prefixShift cs i t-rowShift cs i j t θ| ≤ (j:ℝ)*δ := by
  induction cs generalizing n i with
  | nil => simp at h
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have tail : ∀ i, |phases cs a i-θ| ≤ δ := fun i => by simpa [phases] using p i.succ
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      have e : j = cs.length := by omega
      subst j
      have hh := row_mass_control tail
      simp [prefixShift,rowShift,first_row_mass hv]
      convert hh using 2
      ring
    | succ i =>
      simpa [prefixShift,rowShift] using ih hv tail i (by omega)

theorem simultaneous_phase_centers {cs : List ℕ} {n : ℕ} {t : ℝ}
    (hm : 2 ≤ cs.length) (hn : cs.length+1 ≤ n) (ht : threshold cs.length ≤ t)
    (root : t^(cs.length+1) = n) (opt : Optimal n (cs.length+1) cs)
    (i j : ℕ) (h : i+j+1 = cs.length) :
    |((cs[i]'(by omega)):ℝ)-t^(j+1)-rowShift cs i j t (rowPhase t cs n)*t^j| ≤
      (2^(j+1)*width cs.length^2/t+(j:ℝ)*phaseRadius cs.length t)*t^j := by
  have hp : 0 < t := by linarith [(max_le_iff.mp ht).1]
  have hl := optimal_linear hm hn ht root opt i j h
  have hs := prefix_phase_control (t := t) opt.1 (individual_phase_bound hm hn ht root opt) i j h
  let X := ((cs[i]'(by omega)):ℝ)-t^(j+1)
  let A := prefixShift cs i t
  let B := rowShift cs i j t (rowPhase t cs n)
  change |X-B*t^j| ≤ _
  rw [show X-B*t^j = (X-A*t^j)+(A-B)*t^j by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (pow_pos hp j),add_mul,div_mul_eq_mul_div]
  exact add_le_add ((le_div_iff₀ hp).mpr hl) (mul_le_mul_of_nonneg_right hs (pow_pos hp j).le)


def sumSlack (m : ℕ) (t : ℝ) :=
  2*(m:ℝ)*phaseBudget m t+16*(phaseBudget m t)^2

/-- Exclude all other integers even at a half-integer. Away from the
transition the squared gap to any competing integer is at least
one minus twice the distance to the nearest integer. -/
theorem first_row_rounding {cs : List ℕ} {n : ℕ} {t : ℝ}
    (hm : 2 ≤ cs.length) (hn : cs.length+1 ≤ n) (ht : threshold cs.length ≤ t)
    (root : t^(cs.length+1) = n) (opt : Optimal n (cs.length+1) cs)
    (small : sumSlack cs.length t ≤ 5/16) :
    let x := ((cs.length:ℝ)+1)*t-(cs.length:ℝ)/2
    let a : ℤ := firstRow cs n
    |x-(a:ℝ)| ≤ 3/4 ∧ (a = ⌊x⌋ ∨ a = ⌈x⌉) ∧
      (sumSlack cs.length t < 1-2*|center cs.length t| → a = round x) := by
  let x := ((cs.length:ℝ)+1)*t-(cs.length:ℝ)/2
  let a : ℤ := firstRow cs n
  let D := |center cs.length t|
  change |x-(a:ℝ)| ≤ 3/4 ∧ (a = ⌊x⌋ ∨ a = ⌈x⌉) ∧
    (sumSlack cs.length t < 1-2*D → a = round x)
  have hd : D ≤ 1/2 := center_bound _ _
  have hs : |x-(a:ℝ)|^2 ≤ D^2+sumSlack cs.length t := by
    unfold D a x sumSlack
    rw [sq_abs,sq_abs,Int.cast_natCast]
    linarith only [optimizer_sum_filter hm hn ht root opt]
  have hl : |x-(a:ℝ)| ≤ 3/4 := by
    have dn : 0 ≤ D := abs_nonneg _
    nlinarith only [hs,small,mul_self_le_mul_self dn hd]
  refine ⟨hl,rounding_of_distance (by rw [abs_sub_comm]; exact lt_of_le_of_lt hl (by norm_num)),?_⟩
  intro gap
  by_contra neq
  have far : 1 ≤ |(a:ℝ)-(round x:ℝ)| := by
    rcases lt_or_gt_of_ne (show a ≠ round x from neq) with h|h
    · have h' : (a:ℝ)+1 ≤ (round x:ℝ) := by exact_mod_cast (show a+1 ≤ round x by omega)
      linarith only [h',neg_le_abs ((a:ℝ)-(round x:ℝ))]
    · have h' : (round x:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (show round x+1 ≤ a by omega)
      linarith only [h',le_abs_self ((a:ℝ)-(round x:ℝ))]
  have sep := far.trans (abs_sub_le (a:ℝ) x (round x:ℝ))
  rw [abs_sub_comm (a:ℝ) x] at sep
  change 1 ≤ |x-(a:ℝ)|+D at sep
  have lower := mul_self_le_mul_self (show 0 ≤ 1-D by linarith)
    (show 1-D ≤ |x-(a:ℝ)| by linarith)
  change sumSlack cs.length t < 1-2*D at gap
  linarith only [hs,lower,gap]


def shiftSum (t : ℝ) : List ℕ → ℕ → ℤ
  | [], n => (n:ℤ)-⌊t⌋
  | a::cs, n => ((n/a:ℕ):ℤ)-⌊t⌋+shiftSum t cs a

theorem shift_sum_eq (t : ℝ) (cs : List ℕ) (n : ℕ) :
    shiftSum t cs n = (firstRow cs n:ℤ)-((cs.length:ℤ)+1)*⌊t⌋ := by
  induction cs generalizing n with
  | nil => simp [shiftSum,firstRow]
  | cons a cs ih =>
    rw [shiftSum,ih,firstRow,List.length_cons]
    push_cast
    ring

theorem bounded_integer_shifts {cs : List ℕ} {n : ℕ} {t : ℝ}
    (hm : 2 ≤ cs.length) (hn : cs.length+1 ≤ n) (ht : threshold cs.length ≤ t)
    (root : t^(cs.length+1) = n) (opt : Optimal n (cs.length+1) cs) :
    All (fun x => |(↑(⌊x⌋-⌊t⌋ : ℤ):ℝ)| ≤ width cs.length+1) cs n := by
  apply (optimal_band hm hn ht root opt).imp
  intro x hx
  rw [Int.cast_sub]
  obtain ⟨hl,hu⟩ := abs_le.mp hx.2.2
  exact abs_le.mpr ⟨by linarith [Int.floor_le t,Int.lt_floor_add_one x],
    by linarith [Int.floor_le x,Int.lt_floor_add_one t]⟩

theorem centered_shift_eq (cs : List ℕ) (i j : ℕ) (t θ : ℝ)
    (h : i+j+1 = cs.length) :
    rowShift cs i j t θ =
      (shiftSum t (cs.drop (i+1)) (cs[i]?.getD 1):ℝ)-
        ((j:ℝ)+1)*Int.fract t+(j:ℝ)*θ := by
  rw [rowShift,shift_sum_eq,List.length_drop,show cs.length-(i+1) = j by omega,Int.fract]
  push_cast
  ring

end Coins
