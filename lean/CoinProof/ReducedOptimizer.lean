import CoinProof.Priority
import CoinProof.NestedClosure
import CoinProof.PhaseCenters

noncomputable section
namespace Coins
open Finset

private theorem quotient_energy_ofFn (m : ℕ) (u : Fin (m+1) → ℕ) (t θ : ℝ) :
    quotientCenterEnergy t θ (List.ofFn u) =
      ∑ i, (rowCenter (Fin.last m) t θ (fun i => (u i:ℤ)) i)^2 := by
  induction m with
  | zero =>
    simp [List.ofFn_succ,quotientCenterEnergy,rowCenter]
  | succ m ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ]
    have step : quotientCenterEnergy t θ (u 0 :: List.ofFn (fun j => u j.succ)) =
        ((u 0:ℝ)+θ-t)^2+quotientCenterEnergy t θ (List.ofFn (fun j => u j.succ)) := by
      rw [List.ofFn_succ]
      rfl
    rw [step,ih]
    simp [rowCenter]

/-- The descending list used by the integer realization and the finite
row used by the transfer proof give exactly the same reduced score. -/
theorem reduced_score_ofFn (m : ℕ) (u : Fin (m+2) → ℕ) (t θ : ℝ) :
    let row := List.ofFn u
    let E := quotientCenterEnergy t θ row
    let S := t*((m:ℝ)+1)*θ+E/2-θ*((u 0:ℝ)+θ-t)
    let C₀ := ((row.getLastD 0:ℝ)-((u 0:ℝ)+θ)-((m:ℝ)+1))*P θ
    θ*E/2-C₀/2+(m:ℝ)*θ*P θ/2-phaseMaximum m S/2 =
      reducedScore (Fin.last (m+1)) 0 t θ (fun i => (u i:ℤ)) := by
  dsimp only
  have hlast : (List.ofFn u).getLastD 0 = u (Fin.last (m+1)) := by
    rw [List.ofFn_succ',List.concat_eq_append]
    exact List.getLastD_concat
  rw [hlast,quotient_energy_ofFn]
  have hz : (0 : Fin (m+2)) ≠ Fin.last (m+1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hn : ((m+2:ℕ):ℝ) = (m:ℝ)+2 := by push_cast; ring
  simp only [reducedScore,reducedArgument,halfEnergy,hn,
    rowCenter,ite_true,hz,ite_false,Int.cast_natCast]
  rw [show (m:ℝ)+2-1=m+1 by ring, show (m:ℝ)+2-2=m by ring]
  ring

private def reducedCostError (m : ℕ) (D t δ : ℝ) :=
  (2*seriesError D (m+1)+2*((m:ℝ)+2)*gapCap D)/t +
    ((m:ℝ)+1)*δ*(2*D+δ)/2 + (((m:ℝ)+1)*(2*D+1)+1)*δ/2 + m*δ

private def nestedCongruenceError (m : ℕ) (D t δ : ℝ) :=
  4*((m:ℝ)+2)*gapCap D/t+((m:ℝ)+1)*δ*(2*D+δ)/2+
    ((m:ℝ)+2)*2*D^2/t+δ+((m:ℝ)+1)*δ*D

private def phaseVariance (cs : List ℕ) (N : ℕ) (θ : ℝ) :=
  ∑ i, (phases cs N i-θ)^2

private def rowBase (m : ℕ) (t θ : ℝ) :=
  mainTerm t (m+1)-((m:ℝ)+1)*P θ/2

private theorem finite_row_sum (m : ℕ) (u : Fin (m+2) → ℕ) (t θ : ℝ)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t) :
    ((List.ofFn (fun j => u j.succ)).sum:ℝ)+u 0+((m:ℝ)+1)*θ=((m:ℝ)+2)*t := by
  rw [List.sum_ofFn, Nat.cast_sum]
  rw [Fin.sum_univ_succ] at hs
  linarith only [hs]

private theorem finite_reduced_argument (m : ℕ) (u : Fin (m+2) → ℕ) (t θ : ℝ) :
    reducedArgument (Fin.last (m+1)) 0 t θ (fun i => (u i:ℤ)) =
      t*((m:ℝ)+1)*θ+quotientCenterEnergy t θ (List.ofFn u)/2-θ*((u 0:ℝ)+θ-t) := by
  have hz : (0 : Fin (m+2)) ≠ Fin.last (m+1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [quotient_energy_ofFn]
  simp only [reducedArgument,halfEnergy,rowCenter,Nat.cast_add,Nat.cast_one,hz,ite_false,
    Int.cast_natCast]
  ring

/-- Cost and nested congruence for the same finite row used in the transfer
comparison. Both bounds apply to every admissible system in the given band. -/
theorem finite_row_cost {cs : List ℕ} {m N : ℕ} {t θ D δ : ℝ}
    (hm : 0 < m) (u : Fin (m+2) → ℕ)
    (ht : 1 ≤ t) (hd : 0 ≤ D) (v : Valid cs N)
    (band : All (Band t D) cs N) (root : t^(m+2) = N)
    (row : quotientRow cs N = List.ofFn u) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (phase : ∀ i, |phases cs N i-θ| ≤ δ)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t) :
    let G := phaseMaximum m (reducedArgument (Fin.last (m+1)) 0 t θ (fun i => (u i:ℤ)))
    let J := reducedScore (Fin.last (m+1)) 0 t θ (fun i => (u i:ℤ))
    |t*(mean cs N-rowBase m t θ)-J-t/2*phaseVariance cs N θ-(G-nestedScore cs N)/2| ≤
      reducedCostError m D t δ ∧
    nestedScore cs N ≤ G+nestedCongruenceError m D t δ/m := by
  have hlen : cs.length = m+1 := by
    have h := quotient_row_length cs N
    rw [row,List.length_ofFn] at h
    omega
  cases cs with
  | nil => simp at hlen
  | cons a cs =>
    dsimp only
    have hsum : ((List.ofFn (fun j => u j.succ)).sum:ℝ)+u 0+((a::cs).length:ℝ)*θ =
        (((a::cs).length:ℝ)+1)*t := by
      rw [hlen,Nat.cast_add,Nat.cast_one]
      have h := finite_row_sum m u t θ hs
      linarith only [h]
    have hroot : t^((a::cs).length+1) = N := by rwa [hlen]
    have hrow : quotientRow (a::cs) N = u 0 :: List.ofFn (fun j => u j.succ) := by
      rw [row,List.ofFn_succ]
    have hscore := reduced_score_ofFn m u t θ
    dsimp only at hscore
    rw [finite_reduced_argument]
    constructor
    · have hcost := reduced_actual_cost ht hd v band hroot hrow hθ hθ' phase hsum
      dsimp only at hcost
      have hl : ((a::cs).length:ℝ) = (m:ℝ)+1 := by exact_mod_cast hlen
      have hr : ((m:ℝ)+1)-1=(m:ℝ) := by ring
      have hk : (m:ℝ)+1+1=(m:ℝ)+2 := by ring
      simpa only [phaseVariance,rowBase,reducedCostError,hlen,Nat.cast_add,Nat.cast_one,
        hr,hk,← List.ofFn_succ,hscore] using hcost
    · have hc := reduced_nested_congruence ht hd v band hroot hrow hθ hθ' phase hsum
      dsimp only at hc
      have h := actual_nested_phase_upper (by omega : 2 ≤ (a::cs).length) hc
      have hr : ((m:ℝ)+1)-1=(m:ℝ) := by ring
      have hk : (m:ℝ)+1+1=(m:ℝ)+2 := by ring
      simpa only [nestedCongruenceError,hlen,Nat.cast_add,Nat.cast_one,hr,hk,
        ← List.ofFn_succ] using h

private theorem phase_variance_bound {cs : List ℕ} {N : ℕ} {θ δ : ℝ} (phase : ∀ i, |phases cs N i-θ| ≤ δ) :
    phaseVariance cs N θ ≤ (cs.length:ℝ)*δ^2 := by
  unfold phaseVariance
  calc
    _ ≤ ∑ _ : Fin cs.length, δ^2 := sum_le_sum fun i _ => by
      rw [← sq_abs (phases cs N i-θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (phase i) 2
    _ = _ := by simp

private def witnessBand (m : ℕ) (D : ℝ) := closingRadius m (D+1)

private def witnessPhaseCap (m : ℕ) (D : ℝ) := closingPhaseCap m (D+1)+2

private def witnessCostError (m : ℕ) (D t : ℝ) :=
  let R := witnessBand m D
  let C := witnessPhaseCap m D
  let δ := C/t
  reducedCostError m R t δ + ((m:ℝ)+1)*C^2/(2*t) +
    (nestedCongruenceError m R t δ+2*((m:ℝ)-1)/t)/2

/-- Each bounded natural quotient row of the required sum has a valid
integer witness whose true cost is within a uniform error of the score. -/
theorem finite_row_witness {m N : ℕ} {t θ D : ℝ} (hm : 0 < m)
    (u : Fin (m+2) → ℕ) (ht : 32 ≤ t) (hd : 0 ≤ D)
    (prefixWide : 2*(D+1) ≤ t) (closingWide : 2*witnessBand m D ≤ t)
    (small : closingPhaseCap m (D+1)/t < 1/8)
    (root : t^(m+2) = N) (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t)
    (hq : ∀ i : Fin (m+1), |(u i.succ:ℝ)+θ-t| ≤ D) :
    ∃ cs : List ℕ, cs.length = m+1 ∧ Valid cs N ∧ quotientRow cs N = List.ofFn u ∧
      t*(mean cs N-rowBase m t θ) ≤
        reducedScore (Fin.last (m+1)) 0 t θ (fun i => (u i:ℤ))+witnessCostError m D t := by
  let R := witnessBand m D
  let C := witnessPhaseCap m D
  let δ := C/t
  have hp : 0 < t := by linarith
  have hR : 0 ≤ R := (show 0 ≤ D+1 by linarith).trans (closing_radius_ge (by linarith))
  have hq' : ∀ q ∈ List.ofFn (fun j : Fin (m+1) => u j.succ), |(q:ℝ)+θ-t| ≤ D := by
    intro q h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact hq i
  obtain ⟨cs,hlen,v,row,band,phase,hnest⟩ :=
    prescribed_nested_maximum hm (by simp) ht hd prefixWide closingWide root hθ hθ'
      small (finite_row_sum m u t θ hs) hq'
  have hrow : quotientRow cs N = List.ofFn u := by simpa only [List.ofFn_succ] using row
  have hcost := (finite_row_cost hm u (by linarith : 1 ≤ t) hR v band root hrow
    (by linarith : 0 ≤ θ) (by linarith : θ ≤ 1) phase hs).1
  rw [finite_reduced_argument] at hcost
  have hn := (abs_le.mp hnest).1
  have hv := phase_variance_bound phase
  rw [hlen,Nat.cast_add,Nat.cast_one] at hv
  have hv' : t/2*phaseVariance cs N θ ≤ ((m:ℝ)+1)*C^2/(2*t) := by
    have eq : t/2*(((m:ℝ)+1)*δ^2) = ((m:ℝ)+1)*C^2/(2*t) := by
      dsimp only [δ]
      field_simp
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq eq
  refine ⟨cs,hlen,v,hrow,?_⟩
  have hc := (abs_le.mp hcost).2
  unfold witnessCostError
  dsimp only
  simp only [R,C,witnessBand,witnessPhaseCap,nestedCongruenceError] at hc hv' ⊢
  rw [← List.ofFn_succ] at hn
  linarith only [hc,hn,hv']

private def comparisonError (m : ℕ) (D D' t δ : ℝ) :=
  reducedCostError m D t δ+nestedCongruenceError m D t δ/(2*m)+witnessCostError m D' t

/-- Uniform comparison between an actual optimizer and a prescribed row
realized by an admissible competitor at the same endpoint. -/
theorem finite_row_compare {cs : List ℕ} {m N : ℕ} {t θ D D' δ : ℝ}
    (hm : 0 < m) (u u' : Fin (m+2) → ℕ) (ht : 32 ≤ t) (hd : 0 ≤ D) (hd' : 0 ≤ D')
    (prefixWide : 2*(D'+1) ≤ t) (closingWide : 2*witnessBand m D' ≤ t)
    (small : closingPhaseCap m (D'+1)/t < 1/8)
    (root : t^(m+2) = N) (opt : Optimal N (m+2) cs)
    (band : All (Band t D) cs N) (row : quotientRow cs N = List.ofFn u)
    (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8) (phase : ∀ i, |phases cs N i-θ| ≤ δ)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t) (sameSum : ∑ i,u i = ∑ i,u' i)
    (hq : ∀ i : Fin (m+1), |(u' i.succ:ℝ)+θ-t| ≤ D') :
    reducedScore (Fin.last (m+1)) 0 t θ (fun i => (u i:ℤ))+t/2*phaseVariance cs N θ ≤
      reducedScore (Fin.last (m+1)) 0 t θ (fun i => (u' i:ℤ))+comparisonError m D D' t δ := by
  have hs' : (∑ i, (u' i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t := by
    exact_mod_cast (show (∑ i, (u' i:ℝ))=(∑ i,(u i:ℝ)) by exact_mod_cast sameSum.symm) ▸ hs
  obtain ⟨ds,hlen,v,_,hc⟩ :=
    finite_row_witness hm u' ht hd' prefixWide closingWide small root hθ hθ' hs' hq
  obtain ⟨hb,hn⟩ := finite_row_cost hm u (by linarith : 1 ≤ t) hd opt.1 band root row
    (by linarith : 0 ≤ θ) (by linarith : θ ≤ 1) phase hs
  have hmean : mean cs N ≤ mean ds N :=
    div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 ds v (by omega)) (vp v).le
  have cmp := mul_le_mul_of_nonneg_left (sub_le_sub_right hmean (rowBase m t θ))
    (show 0 ≤ t by linarith)
  have hlo := (abs_le.mp hb).1
  unfold comparisonError
  rw [show nestedCongruenceError m D t δ/(2*(m:ℝ)) =
    nestedCongruenceError m D t δ/m/2 by ring] 
  linarith only [cmp,hc,hlo,hn]

private theorem quotient_mem_bound {cs : List ℕ} {N : ℕ} {t D : ℝ}
    (v : Valid cs N) (b : All (Band t D) cs N) :
    ∀ q ∈ quotientRow cs N, |(q:ℝ)-t| ≤ D+1 := by
  induction cs generalizing N with
  | nil =>
    intro q h
    simp [quotientRow] at h
    exact h ▸ b.2.2.trans (by linarith)
  | cons a cs ih =>
    intro q h
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    rw [quotientRow,List.mem_cons] at h
    rcases h with rfl|h
    · have eq := frac_eq (vp hv) N
      have hf := frac_mem (vp hv) N
      have hp := b.1.2.2
      rw [show ((N/a:ℕ):ℝ)-t = (N:ℝ)/a-t-frac a N by linarith only [eq]]
      exact (abs_sub _ _).trans (add_le_add hp (by rw [abs_of_nonneg hf.1]; exact hf.2.le))
    · exact ih hv b.2 q h

private theorem unit_transfer_distance {m : ℕ} (u : Fin (m+2) → ℕ)
    (i j k : Fin (m+2)) :
    |(unitTransfer (fun l => (u l:ℤ)) i j k:ℝ)-(u k:ℝ)| ≤ 1 := by
  simp only [unitTransfer,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  split <;> split <;> push_cast <;> ring_nf <;> norm_num

/-- Exclude every row of diameter at least two by comparing with the
integer system realizing its improving unit transfer. -/
private theorem candidate_with_priority {cs : List ℕ} {m N : ℕ} {t θ D δ : ℝ}
    (hm : 0 < m) (u : Fin (m+2) → ℕ) (ht : 32 ≤ t) (hd : 0 ≤ D)
    (prefixWide : 2*(D+3+1) ≤ t) (closingWide : 2*witnessBand m (D+3) ≤ t)
    (small : closingPhaseCap m (D+3+1)/t < 1/8)
    (root : t^(m+2) = N) (opt : Optimal N (m+2) cs)
    (band : All (Band t D) cs N) (row : quotientRow cs N = List.ofFn u)
    (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8) (phase : ∀ i, |phases cs N i-θ| ≤ δ)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t)
    (gap : comparisonError m D (D+3) t δ < 1/128) :
    (∀ i j, rowCenter (Fin.last (m+1)) t θ (fun l => (u l:ℤ)) i-
      rowCenter (Fin.last (m+1)) t θ (fun l => (u l:ℤ)) j < 2) ∧
    reducedCandidate (Fin.last (m+1)) t (fun l => (u l:ℤ)) ∧
    (2 ≤ m → PriorityPattern (Fin.last (m+1)) 0 (fun l => (u l:ℤ))) := by
  let p := Fin.last (m+1)
  let q : Fin (m+2) → ℤ := fun l => u l
  have cmp (i j : Fin (m+2)) :
      reducedScore p 0 t θ q ≤ reducedScore p 0 t θ (unitTransfer q i j)+
        comparisonError m D (D+3) t δ := by
    let r := unitTransfer q i j
    have hu (k : Fin (m+2)) : |(u k:ℝ)-t| ≤ D+1 :=
      quotient_mem_bound opt.1 band _ (row ▸ (List.mem_ofFn.mpr ⟨k,rfl⟩))
    have hr (k : Fin (m+2)) : |(r k:ℝ)-t| ≤ D+2 := by
      exact (abs_sub_le (r k:ℝ) (u k:ℝ) t).trans
        ((add_le_add (unit_transfer_distance u i j k) (hu k)).trans_eq (by ring))
    have hr₀ (k : Fin (m+2)) : 0 ≤ r k := by
      exact_mod_cast (show (0:ℝ) ≤ (r k:ℝ) by linarith only [(abs_le.mp (hr k)).1,prefixWide,hd])
    let u' (k : Fin (m+2)) := (r k).toNat
    have hcast : (fun k => (u' k:ℤ)) = r := funext fun k => Int.toNat_of_nonneg (hr₀ k)
    have hsum : ∑ k,u k = ∑ k,u' k := by
      have hh := (transfer_preserves_sum q i j).symm
      change (∑ k,q k) = ∑ k,r k at hh
      rw [← hcast] at hh
      dsimp only [q] at hh
      exact_mod_cast hh
    have hq (k : Fin (m+1)) : |(u' k.succ:ℝ)+θ-t| ≤ D+3 := by
      have h := congrFun hcast k.succ
      have he : (u' k.succ:ℝ) = (r k.succ:ℝ) := by exact_mod_cast h
      rw [he,show (r k.succ:ℝ)+θ-t=((r k.succ:ℝ)-t)+θ by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hr k.succ)
        (abs_le.mpr ⟨by linarith,by linarith⟩ : |θ| ≤ 1)).trans_eq (by ring))
    have h := finite_row_compare hm u u' ht hd (by linarith : 0 ≤ D+3) prefixWide closingWide
      small root opt band row hθ hθ' phase hs hsum hq
    rw [hcast] at h
    have hv : 0 ≤ t/2*phaseVariance cs N θ := by
      apply mul_nonneg (by positivity)
      exact sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h,hv]
  have zero : ∑ i,rowCenter p t θ q i = 0 := by
    apply center_sum_zero
    have hk : ((m+2:ℕ):ℝ)=(m:ℝ)+2 := by push_cast; ring
    simp only [q,Int.cast_natCast,hk]
    linarith only [hs]
  have hp : p ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [p] at this
  have hgap : comparisonError m D (D+3) t δ < θ^2/2 := by
    nlinarith only [gap,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/8) hθ]
  have diam := reduced_diameter p 0 t θ q (by omega) hp (by linarith) (by linarith) _ hgap cmp
  refine ⟨diam,reduced_candidate_of_diameter p t θ q (by omega) zero diam,?_⟩
  intro hm₂
  apply priority_classification p 0 hp q
  exact priority_of_comparison p 0 hp (by omega) q t θ hθ hθ'
    (fun i j => (cmp i j).trans_lt (add_lt_add_left gap _))

theorem reduced_candidate_of_actual_comparisons {cs : List ℕ} {m N : ℕ} {t θ D δ : ℝ}
    (hm : 0 < m) (u : Fin (m+2) → ℕ) (ht : 32 ≤ t) (hd : 0 ≤ D)
    (prefixWide : 2*(D+3+1) ≤ t) (closingWide : 2*witnessBand m (D+3) ≤ t)
    (small : closingPhaseCap m (D+3+1)/t < 1/8)
    (root : t^(m+2) = N) (opt : Optimal N (m+2) cs)
    (band : All (Band t D) cs N) (row : quotientRow cs N = List.ofFn u)
    (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8) (phase : ∀ i, |phases cs N i-θ| ≤ δ)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t)
    (gap : comparisonError m D (D+3) t δ < 1/128) :
    (∀ i j, rowCenter (Fin.last (m+1)) t θ (fun l => (u l:ℤ)) i-
      rowCenter (Fin.last (m+1)) t θ (fun l => (u l:ℤ)) j < 2) ∧
    reducedCandidate (Fin.last (m+1)) t (fun l => (u l:ℤ)) := by
  have h := candidate_with_priority hm u ht hd prefixWide closingWide small root opt band row
    hθ hθ' phase hs gap
  exact ⟨h.1,h.2.1⟩

private theorem comparison_error_bound (m : ℕ) (D D' : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t δ : ℝ}, 1 ≤ t → 0 ≤ δ → δ ≤ 1 →
      comparisonError m D D' t δ ≤ K*(δ+1/t) := by
  let R := witnessBand m D'
  let e := witnessPhaseCap m D'
  let a (x : ℝ) := 2*seriesError x (m+1)+2*((m:ℝ)+2)*gapCap x
  let b (x : ℝ) := ((m:ℝ)+1)*x+(((m:ℝ)+1)*(2*x+1)+1)/2+m
  let c := ((m:ℝ)+1)/2
  let d (x : ℝ) := 4*((m:ℝ)+2)*gapCap x+((m:ℝ)+2)*2*x^2
  let f (x : ℝ) := 2*((m:ℝ)+1)*x+1
  let A := a D+d D/(2*m)+a R+b R*e+((m:ℝ)+1)*e^2/2+(d R+f R*e+2*((m:ℝ)-1))/2
  let B := b D+f D/(2*m)
  let C := c+c/(2*m)
  let E := c*e^2+c*e^2/2
  refine ⟨|A|+|B|+|C|+|E|,by positivity,?_⟩
  intro t δ ht hδ hδ'
  have eq : comparisonError m D D' t δ = A*(1/t)+B*δ+C*δ^2+E*(1/t)^2 := by
    dsimp [comparisonError,reducedCostError,nestedCongruenceError,witnessCostError,A,B,C,E,a,b,c,d,f]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have inv₀ : 0 ≤ 1/t := by positivity
  have inv₁ : 1/t ≤ 1 := div_le_self (by norm_num) ht
  have H (x z : ℝ) (hz : 0 ≤ z) (hu : z ≤ δ+1/t) :
      x*z ≤ |x| *(δ+1/t) :=
    mul_le_mul (le_abs_self _) hu hz (abs_nonneg _)
  rw [eq]
  have hδ₂ : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hδ' hδ]
  have hi₂ : (1/t)^2 ≤ 1/t := by nlinarith only [mul_le_mul_of_nonneg_left inv₁ inv₀]
  exact (add_le_add (add_le_add (add_le_add (H A _ inv₀ (by linarith))
    (H B _ hδ (by linarith))) (H C (δ^2) (sq_nonneg δ) (by linarith)))
    (H E ((1/t)^2) (sq_nonneg (1/t)) (by linarith))).trans_eq (by ring)

private theorem finite_row_sharp {cs : List ℕ} {m N : ℕ} {t θ D K : ℝ}
    (hm : 0 < m) (u : Fin (m+2) → ℕ) (ht : 32 ≤ t) (hd : 0 ≤ D) (hK : 0 ≤ K)
    (prefixWide : 2*(D+3+1) ≤ t) (closingWide : 2*witnessBand m (D+3) ≤ t)
    (small : closingPhaseCap m (D+3+1)/t < 1/8)
    (root : t^(m+2) = N) (opt : Optimal N (m+2) cs)
    (band : All (Band t D) cs N) (row : quotientRow cs N = List.ofFn u)
    (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8) (phase : ∀ i, |phases cs N i-θ| ≤ 1)
    (hs : (∑ i, (u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t)
    (err : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → comparisonError m D (D+3) t δ ≤ K*(δ+1/t)) :
    ∀ i, |phases cs N i-θ| ≤ (2*K+1)/t := by
  have hp : 0 < t := by linarith
  have hlen : cs.length = m+1 := by have := opt.2.1; omega
  have hq (k : Fin (m+1)) : |(u k.succ:ℝ)+θ-t| ≤ D+3 := by
    have hu := quotient_mem_bound opt.1 band (u k.succ)
      (row ▸ (List.mem_ofFn.mpr ⟨k.succ,rfl⟩))
    rw [show (u k.succ:ℝ)+θ-t=((u k.succ:ℝ)-t)+θ by ring]
    exact (abs_add_le _ _).trans ((add_le_add hu
      (abs_le.mpr ⟨by linarith,by linarith⟩ : |θ| ≤ 1)).trans (by linarith))
  let f (i : Fin cs.length) := |phases cs N i-θ|
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (univ : Finset (Fin cs.length)) f
    ⟨⟨0,by omega⟩,mem_univ _⟩
  let η := f j
  have hη : 0 ≤ η := abs_nonneg _
  have hη' : η ≤ 1 := phase j
  have hphase (i : Fin cs.length) : |phases cs N i-θ| ≤ η := hmax i (mem_univ _)
  have hc := finite_row_compare hm u u ht hd (by linarith : 0 ≤ D+3) prefixWide closingWide
    small root opt band row hθ hθ' hphase hs rfl hq
  have hsingle : η^2 ≤ phaseVariance cs N θ := by
    change |phases cs N j-θ|^2 ≤ _
    rw [sq_abs]
    exact single_le_sum (fun i _ => sq_nonneg (phases cs N i-θ)) hj
  have hsquare : η^2 ≤ (2*K)*(η/t+1/t^2) := by
    have h := mul_le_mul_of_nonneg_left hsingle (show 0 ≤ t/2 by positivity)
    have h' : (t/2)*η^2 ≤ K*(η+1/t) := by linarith only [h,hc,err hη hη']
    have hh := (le_div_iff₀ hp).mpr (show η^2*t ≤ 2*(K*(η+1/t)) by linarith only [h'])
    convert hh using 1
    field_simp
  have hsharp := reciprocal_phase_bound hp hη (by positivity : 0 ≤ 2*K) hsquare
  intro i
  exact (hphase i).trans ((le_div_iff₀ hp).mpr hsharp)

open Filter Topology

private theorem phase_radius_tendsto_zero (m : ℕ) :
    Tendsto (phaseRadius m) atTop (nhds 0) := by
  have inv : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have budget : Tendsto (phaseBudget m) atTop (nhds 0) := by
    simpa [phaseBudget,div_eq_mul_inv] using
      (tendsto_const_nhds.mul inv (a := U m)).add
        (tendsto_const_nhds.mul inv (a := errK m*(width m+1)))
  have two : Tendsto (fun t => 2*phaseBudget m t) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul budget (a := (2:ℝ))
  have four : Tendsto (fun t => 4*phaseBudget m t) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul budget (a := (4:ℝ))
  have sq : Tendsto (fun t => Real.sqrt (2*phaseBudget m t)) atTop (nhds 0) := by
    have h : Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto
    exact h.comp two
  simpa only [zero_add] using sq.add four

private theorem sum_slack_tendsto_zero (m : ℕ) :
    Tendsto (sumSlack m) atTop (nhds 0) := by
  have inv : Tendsto (fun t : ℝ => t⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have b : Tendsto (phaseBudget m) atTop (nhds 0) := by
    simpa [phaseBudget,div_eq_mul_inv] using
      (tendsto_const_nhds.mul inv (a := U m)).add
        (tendsto_const_nhds.mul inv (a := errK m*(width m+1)))
  have h := (tendsto_const_nhds.mul b (a := 2*(m:ℝ))).add
    (tendsto_const_nhds.mul (b.pow 2) (a := (16:ℝ)))
  norm_num at h
  exact h

private theorem finite_quotient_row {cs : List ℕ} {m N : ℕ} (h : cs.length = m+1) :
    ∃ u : Fin (m+2) → ℕ, quotientRow cs N = List.ofFn u := by
  let row := quotientRow cs N
  have hlen : row.length = m+2 := by rw [quotient_row_length,h]
  refine ⟨fun i => row.get (Fin.cast hlen.symm i),?_⟩
  change row = _
  exact (List.ofFn_get row).symm.trans (List.ofFn_congr hlen (List.get row))

private theorem row_sum_eq {cs : List ℕ} {m N : ℕ} {t : ℝ} (h : cs.length = m+1)
    {u : Fin (m+2) → ℕ} (row : quotientRow cs N = List.ofFn u) :
    (∑ i, (u i:ℝ))+((m:ℝ)+1)*rowPhase t cs N=((m:ℝ)+2)*t := by
  have hs : ∑ i,u i = firstRow cs N := by
    rw [← quotient_row_sum cs N,row,List.sum_ofFn]
  rw [← Nat.cast_sum,hs,rowPhase,h,Nat.cast_add,Nat.cast_one]
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

/-- At every sufficiently large endpoint, every optimizer has a quotient
row on the bounded reduced list. The threshold is uniform in the optimizer
and in the root phase. -/
theorem eventual_priority_candidates (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ {N : ℕ} {cs : List ℕ}, m+2 ≤ N → t^(m+2) = N →
      Optimal N (m+2) cs →
      ∃ u : Fin (m+2) → ℕ, quotientRow cs N = List.ofFn u ∧
        (∀ i j, rowCenter (Fin.last (m+1)) t (rowPhase t cs N) (fun l => (u l:ℤ)) i-
          rowCenter (Fin.last (m+1)) t (rowPhase t cs N) (fun l => (u l:ℤ)) j < 2) ∧
        reducedCandidate (Fin.last (m+1)) t (fun l => (u l:ℤ)) ∧
        (∀ i, |phases cs N i-rowPhase t cs N| ≤ C/t) ∧
        (2 ≤ m → PriorityPattern (Fin.last (m+1)) 0 (fun l => (u l:ℤ))) := by
  let D := width (m+1)
  have hd : 0 ≤ D := by unfold D width errK; positivity
  obtain ⟨K,hK,err⟩ := comparison_error_bound m D (D+3)
  refine ⟨2*K+1,by positivity,?_⟩
  have radius := phase_radius_tendsto_zero (m+1)
  have hi : Tendsto (fun t : ℝ => 1/t) atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hgap : Tendsto (fun t => K*(phaseRadius (m+1) t+1/t)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (radius.add hi) (a := K)
  have hsmall : Tendsto (fun t => closingPhaseCap m (D+3+1)/t) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_zero] using
      tendsto_const_nhds.mul hi (a := closingPhaseCap m (D+3+1))
  filter_upwards [
    eventually_ge_atTop (threshold (m+1)), eventually_ge_atTop (32:ℝ),
    eventually_ge_atTop (2*(D+3+1)), eventually_ge_atTop (2*witnessBand m (D+3)),
    (sum_slack_tendsto_zero (m+1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<5/16)),
    radius.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hgap.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/128)),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with t th ht wide wider slack rad small smallPhase N cs hN root opt
  have hlen : cs.length = m+1 := by have := opt.2.1; omega
  have phase := individual_phase_bound (t := t) (by omega : 2 ≤ cs.length) (by omega : cs.length+1 ≤ N)
    (by simpa only [hlen] using th) (by simpa only [hlen] using root) (by simpa only [hlen] using opt)
  have band := optimal_band (by omega : 2 ≤ m+1) hN th root opt
  obtain ⟨u,row⟩ := finite_quotient_row (N := N) hlen
  have δ₀ : 0 ≤ phaseRadius (m+1) t := by
    have hh := phase ⟨0,by omega⟩
    simpa only [hlen] using (abs_nonneg _).trans hh
  have hf := (first_row_rounding (t := t) (by omega : 2 ≤ cs.length) (by omega : cs.length+1 ≤ N)
    (by simpa only [hlen] using th) (by simpa only [hlen] using root) (by simpa only [hlen] using opt)
    (by rw [hlen]; exact le_of_lt slack)).1
  rw [Int.cast_natCast,hlen,Nat.cast_add,Nat.cast_one] at hf
  have hmpos : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hm₂ : (2:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have hθ : 1/8 ≤ rowPhase t cs N := by
    rw [rowPhase,hlen,Nat.cast_add,Nat.cast_one,le_div_iff₀ hmpos]
    linarith only [(abs_le.mp hf).1,hm₂]
  have hθ' : rowPhase t cs N ≤ 7/8 := by
    rw [rowPhase,hlen,Nat.cast_add,Nat.cast_one,div_le_iff₀ hmpos]
    linarith only [(abs_le.mp hf).2,hm₂]
  have h := candidate_with_priority hm u ht hd wide wider smallPhase root opt
    band row hθ hθ' (by simpa only [hlen] using phase) (row_sum_eq hlen row)
    ((err (by linarith : 1 ≤ t) δ₀ (le_of_lt rad)).trans_lt small)
  have hsharp := finite_row_sharp hm u ht hd hK wide wider smallPhase root opt
    band row hθ hθ' (fun i => (phase i).trans (by simpa only [hlen] using le_of_lt rad))
    (row_sum_eq hlen row) (fun h₀ h₁ => err (by linarith) h₀ h₁)
  exact ⟨u,row,h.1,h.2.1,hsharp,h.2.2⟩

theorem eventual_reduced_candidates (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ {N : ℕ} {cs : List ℕ}, m+2 ≤ N → t^(m+2) = N →
      Optimal N (m+2) cs →
      ∃ u : Fin (m+2) → ℕ, quotientRow cs N = List.ofFn u ∧
        (∀ i j, rowCenter (Fin.last (m+1)) t (rowPhase t cs N) (fun l => (u l:ℤ)) i-
          rowCenter (Fin.last (m+1)) t (rowPhase t cs N) (fun l => (u l:ℤ)) j < 2) ∧
        reducedCandidate (Fin.last (m+1)) t (fun l => (u l:ℤ)) ∧
        (∀ i, |phases cs N i-rowPhase t cs N| ≤ C/t) := by
  obtain ⟨C,hC,event⟩ := eventual_priority_candidates m hm
  refine ⟨C,hC,?_⟩
  filter_upwards [event] with t ev N cs hN root opt
  obtain ⟨u,row,diam,cand,phase,_⟩ := ev hN root opt
  exact ⟨u,row,diam,cand,phase⟩

/-- The common phase assigned to a finite quotient row. -/
def quotientRowPhase {m : ℕ} (t : ℝ) (u : Fin (m+2) → ℕ) :=
  (((m:ℝ)+2)*t-∑ i,(u i:ℝ))/((m:ℝ)+1)

/-- The manuscript list, keeping the middle permutations as separate rows. -/
def ReducedListedRow {m : ℕ} (t : ℝ) (u : Fin (m+2) → ℕ) : Prop :=
  |((m:ℝ)+2)*t-((m:ℝ)+1)/2-∑ i,(u i:ℝ)| ≤ 3/4 ∧
  reducedCandidate (Fin.last (m+1)) t (fun i => (u i:ℤ))

def reducedListedValue {m : ℕ} (t : ℝ) (u : Fin (m+2) → ℕ) :=
  rowBase m t (quotientRowPhase t u)+
    reducedScore (Fin.last (m+1)) 0 t (quotientRowPhase t u) (fun i => (u i:ℤ))/t

private theorem listed_phase {m : ℕ} (hm : 0 < m) {t : ℝ} {u : Fin (m+2) → ℕ}
    (h : ReducedListedRow t u) :
    let θ := quotientRowPhase t u
    1/8 ≤ θ ∧ θ ≤ 7/8 ∧
      (∑ i,(u i:ℝ))+((m:ℝ)+1)*θ=((m:ℝ)+2)*t := by
  dsimp only [quotientRowPhase]
  have hp : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hm' : (2:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  obtain ⟨hl,hu⟩ := abs_le.mp h.1
  refine ⟨(le_div_iff₀ hp).mpr (by linarith only [hm',hl]),
    (div_le_iff₀ hp).mpr (by linarith only [hm',hu]),?_⟩
  field_simp
  ring

private theorem listed_tail_bound {m : ℕ} (hm : 0 < m) {t : ℝ} {u : Fin (m+2) → ℕ}
    (h : ReducedListedRow t u) (i : Fin (m+1)) :
    |(u i.castSucc:ℝ)+quotientRowPhase t u-t| ≤ 2 := by
  let p := Fin.last (m+1)
  let q : Fin (m+2) → ℤ := fun i => u i
  let θ := quotientRowPhase t u
  let y := rowCenter p t θ q
  let s := (univ : Finset (Fin (m+2))).erase p
  let a := (∑ j ∈ s,q j)/((m+2:ℕ)-1:ℤ)
  have hc : s.card = m+1 := by simp [s]
  have hik : i.castSucc ≠ p := Fin.castSucc_ne_last i
  have hb (j : Fin (m+2)) (hj : j ∈ s) :
      y i.castSucc - 1 ≤ y j ∧ y j ≤ y i.castSucc+1 := by
    have hjp : j ≠ p := (mem_erase.mp hj).1
    have h₁ : q i.castSucc = a ∨ q i.castSucc = a+1 := h.2.2 _ hik
    have h₂ : q j = a ∨ q j = a+1 := h.2.2 _ hjp
    dsimp only [y,rowCenter]
    rw [if_neg hik,if_neg hjp]
    rcases h₁ with e|e <;> rcases h₂ with e'|e' <;>
      rw [e,e'] <;> push_cast <;> constructor <;> linarith
  have hz : ∑ j,y j = 0 := by
    apply center_sum_zero
    have hs := (listed_phase hm h).2.2
    have hk : ((m+2:ℕ):ℝ)=(m:ℝ)+2 := by push_cast; ring
    simp only [q,Int.cast_natCast,hk]
    linarith only [hs]
  have sy := sum_erase_add (s := (univ : Finset (Fin (m+2)))) y (mem_univ p)
  change (∑ j ∈ s,y j)+y p = ∑ j,y j at sy
  rw [hz] at sy
  have hlo := sum_le_sum (fun j hj => (hb j hj).1)
  have hup := sum_le_sum (fun j hj => (hb j hj).2)
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one] at hlo hup
  have hp : |y p| < 2 := by simpa [y,rowCenter,q] using h.2.1
  have hm' : (2:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have hy : |y i.castSucc| ≤ 2 := abs_le.mpr ⟨by
    by_contra! hbad
    have hh := mul_le_mul_of_nonneg_left (show y i.castSucc+1 ≤ -1 by linarith) (by positivity : 0 ≤ (m:ℝ)+1)
    linarith only [hh,hup,sy,(abs_lt.mp hp).2,hm'],by
    by_contra! hbad
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ y i.castSucc-1 by linarith) (by positivity : 0 ≤ (m:ℝ)+1)
    linarith only [hh,hlo,sy,(abs_lt.mp hp).1,hm']⟩
  simpa only [y,rowCenter,hik,ite_false,q,Int.cast_natCast,θ] using hy

private theorem witness_error_nonneg {m : ℕ} {D t : ℝ} (hm : 0 < m)
    (hd : 0 ≤ D) (ht : 0 < t) : 0 ≤ witnessCostError m D t := by
  have hr : 0 ≤ witnessBand m D := (show 0 ≤ D+1 by linarith).trans (closing_radius_ge (by linarith))
  have he : 0 ≤ witnessPhaseCap m D := by unfold witnessPhaseCap closingPhaseCap; positivity
  have hc (j : ℕ) : 0 ≤ corrCap (witnessBand m D) j := by
    induction j with
    | zero => simp [corrCap]
    | succ j ih => exact add_nonneg (layerCap_nn hr j) ih
  have hcap := hc (m+1)
  have hm' : 0 ≤ (m:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hm)
  unfold witnessCostError reducedCostError nestedCongruenceError seriesError gapCap
  positivity

private theorem comparison_dominates_witness {m : ℕ} {D D' t δ : ℝ}
    (ht : 0 < t) (hd : 0 ≤ D) (hδ : 0 ≤ δ) :
    witnessCostError m D' t ≤ comparisonError m D D' t δ := by
  have hc (j : ℕ) : 0 ≤ corrCap D j := by
    induction j with
    | zero => simp [corrCap]
    | succ j ih => exact add_nonneg (layerCap_nn hd j) ih
  have hcap := hc (m+1)
  unfold comparisonError
  apply le_add_of_nonneg_left
  unfold reducedCostError nestedCongruenceError seriesError gapCap
  positivity

/-- Uniform two-sided estimate for the reduced minimum. Every optimizer
has a listed row within the stated error, and every listed row gives an
upper comparison to the optimum with the same error. -/
theorem eventual_reduced_minimum (m : ℕ) (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop,
    ∀ {N : ℕ} {cs : List ℕ}, m+2 ≤ N → t^(m+2) = N → Optimal N (m+2) cs →
      (∃ u : Fin (m+2) → ℕ, quotientRow cs N = List.ofFn u ∧ ReducedListedRow t u ∧
        |mean cs N-reducedListedValue t u| ≤ B/t^2) ∧
      ∀ u : Fin (m+2) → ℕ, ReducedListedRow t u →
        mean cs N ≤ reducedListedValue t u+B/t^2 := by
  let D := width (m+1)
  have hd : 0 ≤ D := by unfold D width errK; positivity
  obtain ⟨C,hC,event⟩ := eventual_reduced_candidates m hm
  obtain ⟨K,hK,err⟩ := comparison_error_bound m D (D+3)
  refine ⟨K*(C+1),by positivity,?_⟩
  have hi : Tendsto (fun t : ℝ => 1/t) atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hsmall : Tendsto (fun t => closingPhaseCap m (D+3+1)/t) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_zero] using
      tendsto_const_nhds.mul hi (a := closingPhaseCap m (D+3+1))
  filter_upwards [event,eventually_ge_atTop (threshold (m+1)),eventually_ge_atTop (32:ℝ),
    eventually_ge_atTop C,eventually_ge_atTop (2*(D+3+1)),eventually_ge_atTop (2*witnessBand m (D+3)),
    (sum_slack_tendsto_zero (m+1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<5/16)),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with t ev th ht htC wide wider slack small N cs hN root opt
  have hp : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlen : cs.length = m+1 := by have := opt.2.1; omega
  have hsum (u : Fin (m+2) → ℕ) (row : quotientRow cs N = List.ofFn u) :
      (∑ i,(u i:ℝ))=firstRow cs N := by
    have hh := quotient_row_sum cs N
    rw [row,List.sum_ofFn] at hh
    exact_mod_cast hh
  have hbound : comparisonError m D (D+3) t (C/t) ≤ K*(C+1)/t :=
    (err ht1 (by positivity) ((div_le_iff₀ hp).mpr (by linarith))).trans_eq (by ring)
  have compare (u : Fin (m+2) → ℕ) (listed : ReducedListedRow t u) :
      mean cs N ≤ reducedListedValue t u+K*(C+1)/t^2 := by
    obtain ⟨hθ,hθ',hs⟩ := listed_phase hm listed
    have hq (i : Fin (m+1)) : |(u i.succ:ℝ)+quotientRowPhase t u-t| ≤ D+3 := by
      generalize i.succ = j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have hb := listed.2.1
        simp only [Int.cast_natCast] at hb
        rw [show (u (Fin.last (m+1)):ℝ)+quotientRowPhase t u-t =
          ((u (Fin.last (m+1)):ℝ)-t)+quotientRowPhase t u by ring]
        exact (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (by linarith : 0 ≤ quotientRowPhase t u)]
          linarith)
      · exact (listed_tail_bound hm listed k).trans (by linarith)
    obtain ⟨ds,hds,v,_,hc⟩ := finite_row_witness hm u ht (by linarith : 0 ≤ D+3)
      wide wider small root hθ hθ' hs hq
    have hmean : mean cs N ≤ mean ds N :=
      div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 ds v (by omega)) (vp v).le
    have hc' := hc.trans (add_le_add_left
      ((comparison_dominates_witness (D' := D+3) hp hd (by positivity : 0 ≤ C/t)).trans hbound) _)
    apply hmean.trans
    unfold reducedListedValue
    have h := (le_div_iff₀ hp).mpr (show (mean ds N-rowBase m t (quotientRowPhase t u))*t ≤ _ by
      simpa only [mul_comm t] using hc')
    convert add_le_add_right h (rowBase m t (quotientRowPhase t u)) using 1 <;> (try field_simp) <;> ring
  obtain ⟨u,row,_,cand,phase⟩ := ev hN root opt
  have hf := (first_row_rounding (t := t) (by omega : 2 ≤ cs.length)
      (by omega : cs.length+1 ≤ N) (by simpa only [hlen] using th)
      (by simpa only [hlen] using root) (by simpa only [hlen] using opt)
      (by rw [hlen]; exact le_of_lt slack)).1
  have listed : ReducedListedRow t u := by
    refine ⟨?_,cand⟩
    rw [hsum u row]
    simpa only [Int.cast_natCast,hlen,Nat.cast_add,Nat.cast_one,add_assoc,
      show (1:ℝ)+1=2 by norm_num] using hf
  have heq : quotientRowPhase t u = rowPhase t cs N := by
    rw [quotientRowPhase,rowPhase,hsum u row,hlen,Nat.cast_add,Nat.cast_one]
    ring
  obtain ⟨hθ,hθ',hs⟩ := listed_phase hm listed
  have band := optimal_band (by omega : 2 ≤ m+1) hN th root opt
  obtain ⟨hb,hn⟩ := finite_row_cost hm u ht1 hd opt.1 band root row
    (by linarith : 0 ≤ quotientRowPhase t u) (by linarith : quotientRowPhase t u ≤ 1)
    (by simpa only [heq] using phase) hs
  have hlo := (abs_le.mp hb).1
  have hv : 0 ≤ t/2*phaseVariance cs N (quotientRowPhase t u) := by
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have hw := witness_error_nonneg hm (by linarith : 0 ≤ D+3) hp
  have hscaled :
      reducedScore (Fin.last (m+1)) 0 t (quotientRowPhase t u) (fun i => (u i:ℤ))-K*(C+1)/t ≤
        t*(mean cs N-rowBase m t (quotientRowPhase t u)) := by
    unfold comparisonError at hbound
    rw [show nestedCongruenceError m D t (C/t)/(2*(m:ℝ)) =
      nestedCongruenceError m D t (C/t)/m/2 by ring] at hbound
    linarith only [hlo,hn,hv,hw,hbound]
  refine ⟨⟨u,row,listed,abs_le.mpr ⟨?_,by linarith only [compare u listed]⟩⟩,compare⟩
  unfold reducedListedValue
  rw [mul_comm t] at hscaled
  have h := (div_le_iff₀ hp).mpr hscaled
  have eq : K*(C+1)/t/t=K*(C+1)/t^2 := by ring
  rw [sub_div,eq] at h
  linarith only [h]

private def reducedKey {m : ℕ} (u : Fin (m+2) → ℕ) : (ℤ × ℤ) × ℤ :=
  ((∑ i,(u i:ℤ),u (Fin.last (m+1))),u 0)

private theorem listed_value_key {m : ℕ} {t : ℝ} {u v : Fin (m+2) → ℕ}
    (hu : ReducedListedRow t u) (hv : ReducedListedRow t v)
    (key : reducedKey u = reducedKey v) : reducedListedValue t u = reducedListedValue t v := by
  obtain ⟨first,last⟩ := Prod.ext_iff.mp key
  obtain ⟨hs,hp⟩ := Prod.ext_iff.mp first
  have hl := last
  change (∑ i,(u i:ℤ))=∑ i,(v i:ℤ) at hs
  change (u (Fin.last (m+1)):ℤ)=(v (Fin.last (m+1)):ℤ) at hp
  change (u 0:ℤ)=(v 0:ℤ) at hl
  have he : quotientRowPhase t u = quotientRowPhase t v := by
    unfold quotientRowPhase
    have hh : (∑ i,(u i:ℝ))=∑ i,(v i:ℝ) := by exact_mod_cast hs
    rw [hh]
  let p := Fin.last (m+1)
  let a := ((∑ i,(u i:ℤ))-(u p:ℤ))/((m+2:ℕ)-1:ℤ)
  have cond (w : Fin (m+2) → ℕ) (hw : ReducedListedRow t w)
      (hs' : (∑ i,(w i:ℤ))=∑ i,(u i:ℤ)) (hp' : (w p:ℤ)=(u p:ℤ))
      (i : Fin (m+2)) (hi : i ≠ p) : (w i:ℤ)=a ∨ (w i:ℤ)=a+1 := by
    have hh := sum_erase_add (s := (univ : Finset (Fin (m+2))))
      (fun i => (w i:ℤ)) (mem_univ p)
    have hx : (∑ j ∈ univ.erase p,(w j:ℤ))=(∑ j,(u j:ℤ))-u p := by
      change (∑ j ∈ univ.erase p,(w j:ℤ))+(w p:ℤ)=∑ j,(w j:ℤ) at hh
      linarith only [hh,hs',hp']
    have hh := hw.2.2 i hi
    change (w i:ℤ)=(∑ j ∈ univ.erase p,(w j:ℤ))/((m+2:ℕ)-1:ℤ) ∨
      (w i:ℤ)=(∑ j ∈ univ.erase p,(w j:ℤ))/((m+2:ℕ)-1:ℤ)+1 at hh
    simpa only [hx,a] using hh
  unfold reducedListedValue
  rw [← he,balanced_score_equal p 0 t _ _ _ a hp hl hs
    (cond u hu rfl rfl) (cond v hv hs.symm hp.symm)]

/-- Middle permutations need no additional scalar evaluations. The entire
reduced list is represented by at most sixteen distinct scalar values. -/
theorem reduced_listed_values (m : ℕ) (t : ℝ) :
    ∃ values : Finset ℝ, values.card ≤ 16 ∧
      ∀ x, x ∈ values ↔ ∃ u : Fin (m+2) → ℕ, ReducedListedRow t u ∧ reducedListedValue t u=x := by
  classical
  let z := ((m:ℝ)+2)*t-((m:ℝ)+1)/2
  let sums : Finset ℤ := {⌊z⌋,⌈z⌉}
  let first : Finset ℤ := {⌊t⌋-1,⌊t⌋,⌊t⌋+1,⌊t⌋+2}
  let ends (k : ℤ × ℤ) : Finset ((ℤ × ℤ) × ℤ) :=
    let a := (k.1-k.2)/((m+2:ℕ)-1:ℤ)
    ({a,a+1}:Finset ℤ).image fun e => (k,e)
  let keys := (sums ×ˢ first).biUnion ends
  have hk : keys.card ≤ 16 := by
    have h₁ : sums.card ≤ 2 := card_le_two
    have h₂ : first.card ≤ 4 := card_le_four
    calc
      _ ≤ (sums ×ˢ first).card * 2 := card_biUnion_le_card_mul _ _ _ fun k _ =>
        card_image_le.trans card_le_two
      _ ≤ 16 := by rw [card_product]; nlinarith
  have mem (u : Fin (m+2) → ℕ) (h : ReducedListedRow t u) : reducedKey u ∈ keys := by
    let s : ℤ := ∑ i,(u i:ℤ)
    let p := Fin.last (m+1)
    have hz : |(s:ℝ)-z| < 1 := by
      have hh := h.1
      rw [abs_sub_comm]
      unfold s z
      push_cast
      exact hh.trans_lt (by norm_num)
    have hs : s ∈ sums := by
      simpa only [sums,mem_insert,mem_singleton] using rounding_of_distance hz
    have hp : (u p:ℤ) ∈ first := by
      simpa only [first,mem_insert,mem_singleton] using first_quotient_four _ _ h.2.1
    have hneq : (0 : Fin (m+2)) ≠ p := by
      intro h
      have := congrArg Fin.val h
      simp [p] at this
    have ha := h.2.2 0 hneq
    have hx : (∑ j ∈ univ.erase p,(u j:ℤ))=s-u p := by
      have hh := sum_erase_add (s := (univ : Finset (Fin (m+2)))) (fun i => (u i:ℤ)) (mem_univ p)
      change (∑ j ∈ univ.erase p,(u j:ℤ))+(u p:ℤ)=s at hh
      omega
    change (u 0:ℤ)=(∑ j ∈ univ.erase p,(u j:ℤ))/((m+2:ℕ)-1:ℤ) ∨
      (u 0:ℤ)=(∑ j ∈ univ.erase p,(u j:ℤ))/((m+2:ℕ)-1:ℤ)+1 at ha
    change ((s,(u p:ℤ)),(u 0:ℤ)) ∈ keys
    apply mem_biUnion.mpr
    refine ⟨(s,(u p:ℤ)),mem_product.mpr ⟨hs,hp⟩,?_⟩
    exact mem_image.mpr ⟨(u 0:ℤ),by simpa only [ends,mem_insert,mem_singleton,hx] using ha,rfl⟩
  let valid := keys.filter (fun k => ∃ u : Fin (m+2) → ℕ, ReducedListedRow t u ∧ reducedKey u=k)
  let score (k : (ℤ × ℤ) × ℤ) : ℝ :=
    if h : ∃ u : Fin (m+2) → ℕ, ReducedListedRow t u ∧ reducedKey u=k
      then reducedListedValue t (Classical.choose h) else 0
  refine ⟨valid.image score,card_image_le.trans ((card_filter_le _ _).trans hk),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨k,hk,hx⟩ := mem_image.mp hx
    have h := (mem_filter.mp hk).2
    exact ⟨Classical.choose h,(Classical.choose_spec h).1,by simpa only [score,dif_pos h] using hx⟩
  · rintro ⟨u,hu,rfl⟩
    let k := reducedKey u
    have h : ∃ v : Fin (m+2) → ℕ, ReducedListedRow t v ∧ reducedKey v=k := ⟨u,hu,rfl⟩
    have hh := Classical.choose_spec h
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem u hu,h⟩,by
      simp only [score,dif_pos h]
      exact listed_value_key hh.1 hu hh.2⟩

/-- The reduced optimizer theorem. The minimum uses at most sixteen
scalar values, the actual row of each optimizer survives, and all its
nonintegral ratios are within a uniform reciprocal-scale phase error. -/
theorem reduced_optimizer_theorem (m : ℕ) (hm : 0 < m) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
    ∀ {N : ℕ} {cs : List ℕ}, m+2 ≤ N → t^(m+2) = N → Optimal N (m+2) cs →
      ∃ (values : Finset ℝ) (hne : values.Nonempty) (u : Fin (m+2) → ℕ),
        values.card ≤ 16 ∧
        (∀ x, x ∈ values ↔
          ∃ w : Fin (m+2) → ℕ, ReducedListedRow t w ∧ reducedListedValue t w=x) ∧
        |mean cs N-values.min' hne| ≤ B/t^2 ∧
        quotientRow cs N = List.ofFn u ∧ ReducedListedRow t u ∧
        (∀ i j, rowCenter (Fin.last (m+1)) t (rowPhase t cs N) (fun l => (u l:ℤ)) i-
          rowCenter (Fin.last (m+1)) t (rowPhase t cs N) (fun l => (u l:ℤ)) j < 2) ∧
        (∀ i, |phases cs N i-rowPhase t cs N| ≤ C/t) ∧
        |reducedListedValue t u-values.min' hne| ≤ 2*B/t^2 := by
  obtain ⟨B,hB,minimum⟩ := eventual_reduced_minimum m hm
  obtain ⟨C,hC,candidate⟩ := eventual_reduced_candidates m hm
  refine ⟨B,C,hB,hC,?_⟩
  filter_upwards [minimum,candidate] with t lo hi N cs hN root opt
  obtain ⟨⟨u,row,listed,close⟩,compare⟩ := lo hN root opt
  obtain ⟨w,hrow,diam,_,phase⟩ := hi hN root opt
  have eq : u=w := List.ofFn_injective (row.symm.trans hrow)
  subst w
  obtain ⟨values,hcard,values_eq⟩ := reduced_listed_values m t
  have hu := (values_eq _).mpr ⟨u,listed,rfl⟩
  let hne : values.Nonempty := ⟨_,hu⟩
  have le_u : values.min' hne ≤ reducedListedValue t u := values.min'_le _ hu
  obtain ⟨v,hv,he⟩ := (values_eq _).mp (min'_mem values hne)
  have hu' := compare v hv
  rw [he] at hu'
  have cost : |mean cs N-values.min' hne| ≤ B/t^2 :=
    abs_le.mpr ⟨by linarith only [le_u,(abs_le.mp close).1],by linarith only [hu']⟩
  refine ⟨values,hne,u,hcard,values_eq,cost,row,listed,diam,phase,?_⟩
  exact (abs_sub_le (reducedListedValue t u) (mean cs N) (values.min' hne)).trans
    ((add_le_add (by simpa only [abs_sub_comm] using close) cost).trans_eq (by ring))

end Coins
