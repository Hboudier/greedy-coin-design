import CoinProof.ReducedList
import CoinProof.DepthCost

noncomputable section
namespace Coins
open Finset Filter

/-- The diagonal interpolation iteration contracts the residual, provided
the derivative estimate has been converted to this uniform secant bound. -/
theorem residual_iteration {C : ℝ → ℝ} {D δ x : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (secant : ∀ a b, |C b-C a-D*(b-a)| ≤ δ*D*|b-a|) :
    |C (x-C x/D)| ≤ δ*|C x| := by
  have h := secant x (x-C x/D)
  rw [show C (x-C x/D)-C x-D*(x-C x/D-x)=C (x-C x/D) by field_simp <;> ring,
    show x-C x/D-x=-(C x/D) by ring,abs_neg,abs_div,abs_of_pos hD] at h
  convert h using 1
  field_simp <;> ring

theorem residual_two_iterations {C : ℝ → ℝ} {D δ x : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (secant : ∀ a b, |C b-C a-D*(b-a)| ≤ δ*D*|b-a|) :
    let b := x-C x/D
    |C (b-C b/D)| ≤ δ^2*|C x| := by
  dsimp only
  have h := residual_iteration (x := x) hD hδ secant
  have h' := residual_iteration (x := x-C x/D) hD hδ secant
  exact h'.trans ((mul_le_mul_of_nonneg_left h hδ).trans_eq (by ring))

/-- The final coordinate of the triangular recurrence is affine.
The unique forced value is bounded by the residual and the slope. -/
theorem forced_coordinate (b slope residual : ℝ) (hs : 1/2 ≤ slope) :
    ∃! x : ℝ, residual+slope*(x-b)=0 := by
  have hp : 0 < slope := by linarith
  refine ⟨b-residual/slope,?_,?_⟩
  · field_simp
    ring
  · intro y hy
    have he : y-b = -residual/slope := (eq_div_iff hp.ne').mpr (by linarith only [hy])
    rw [neg_div] at he
    linarith only [he]

theorem forced_coordinate_bound {b slope residual δ x : ℝ} (hs : 1/2 ≤ slope)
    (hr : |residual| ≤ δ) (hx : residual+slope*(x-b)=0) : |x-b| ≤ 2*δ := by
  have hp : 0 < slope := by linarith
  have he : x-b= -residual/slope := by
    apply (eq_div_iff hp.ne').mpr
    linarith only [hx]
  rw [he,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
  have hd : 0 ≤ δ := (abs_nonneg _).trans hr
  linarith only [hr,mul_le_mul_of_nonneg_right hs hd]

/-- The algebraic row sum makes the forced remainder interior before
using it as a valid greedy digit. -/
theorem forced_remainder {r : ℝ} (hr : 2 ≤ r) {A L φ u er : ℝ}
    (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4)
    (sum : |u+(r-1)*φ-(A-L)| ≤ er) (small : er < 1/8) :
    0 < u ∧ u < 1 := by
  have hp : 0 < r := by linarith
  have he : r*φ=A-L := by rw [hφ]; field_simp
  obtain ⟨hl,hu⟩ := abs_le.mp test
  obtain ⟨h₁,h₂⟩ := abs_le.mp sum
  have hφl : 1/8 ≤ φ := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_left h hp,hr,hl,he]
  have hφu : φ ≤ 7/8 := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_left h hp,hr,hu,he]
  constructor <;> linarith only [hφl,hφu,h₁,h₂,he,small]

/-- Exact phase slack after the proposed row sum has been fixed. -/
theorem row_phase_slack {r : ℕ} (hr : 0 < r) (u : Fin r → ℝ) (A : ℝ) (L : ℤ)
    (sum : ∑ j,u j=A-L) :
    let φ := (A-(L:ℝ))/r
    phaseMaximum r A-∑ j,P (u j) =
       (∑ j,(u j-φ)^2)+
       ((A-r/2-(L:ℝ))^2-intDistance (A-r/2)^2)/r := by
  let φ := (A-(L:ℝ))/r
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hs : ∑ j,u j = (r:ℝ)*φ := by rw [sum]; unfold φ; field_simp
  have he := phase_identity u φ hs
  change _ - (∑ j,u j*(1-u j)) = _
  rw [he]
  unfold phaseMaximum φ
  field_simp
  ring

theorem row_phase_slack_nonneg {r : ℕ} (hr : 0 < r) (u : Fin r → ℝ) (A : ℝ) (L : ℤ)
    (sum : ∑ j,u j=A-L) :
    (∑ j,(u j-(A-(L:ℝ))/r)^2) ≤ phaseMaximum r A-∑ j,P (u j) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have h := row_phase_slack hr u A L sum
  dsimp only at h
  rw [h]
  have hh := pow_le_pow_left₀ (abs_nonneg _) ((intDistance_spec (A-r/2)).2 L) 2
  rw [sq_abs] at hh
  linarith only [div_nonneg (sub_nonneg.mpr hh) hp.le]

theorem row_phase_sum_filter {r : ℕ} (hr : 0 < r) (u : Fin r → ℝ) (A : ℝ) (L : ℤ)
    (sum : ∑ j,u j=A-L) {δ : ℝ}
    (loss : phaseMaximum r A-∑ j,P (u j) ≤ δ) (small : (r:ℝ)*δ ≤ 5/16) :
    |A-r/2-L| ≤ 3/4 ∧
      (L = ⌊A-r/2⌋ ∨ L = ⌈A-r/2⌉) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have he := row_phase_slack hr u A L sum
  dsimp only at he
  have hnn : 0 ≤ ∑ j,(u j-(A-(L:ℝ))/r)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : ((A-r/2-(L:ℝ))^2-intDistance (A-r/2)^2)/r ≤ δ := by linarith
  have hb := (div_le_iff₀ hp).mp hh
  have hD : intDistance (A-r/2)^2 ≤ (1/2)^2 := by
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_sub_round _
  have bound : |A-r/2-L| ≤ 3/4 := by
    have h' : |A-r/2-(L:ℝ)|^2 ≤ (3/4:ℝ)^2 := by
      rw [sq_abs]
      nlinarith only [hb,hD,small]
    by_contra! h
    have hh := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3/4) h
    nlinarith only [h',hh]
  exact ⟨bound,rounding_of_distance (by rw [abs_sub_comm]; exact bound.trans_lt (by norm_num))⟩

/-- Phase error improves from a square-root bound to a reciprocal bound
after comparison with the simultaneous construction. -/
theorem reciprocal_phase_bound {t η M : ℝ} (ht : 0 < t) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (h : η^2 ≤ M*(η/t+1/t^2)) : η*t ≤ M+1 := by
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  have he : M*(η/t+1/t^2)*t^2 = M*(η*t+1) := by field_simp <;> ring
  rw [he] at hh
  by_contra! hbig
  have hpos : 0 < η*t-M-1 := by linarith
  nlinarith only [hh,mul_pos hpos (show 0 < η*t by linarith),hbig,hM]

/-- This invokes the actual optimum predicate, so the competitors in the
exchange comparison must be admissible coin systems of the same size.
The upper comparison bound encodes the derived Taylor and phase losses. -/
theorem reduced_from_greedy_witnesses {cs : List ℕ} {N n : ℕ} (opt : Optimal N n cs)
    (p l : Fin n) (t θ δ : ℝ) (q : Fin n → ℤ)
    (hn : 3 ≤ n) (hpl : p ≠ l) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ht : 0 < t)
    (zero : ∑ i,rowCenter p t θ q i = 0) (small : δ < θ^2/2)
    (witness : ∀ i j, ∃ ds, Valid ds N ∧ ds.length+1=n ∧
      t*(mean ds N-mean cs N) ≤
        reducedScore p l t θ (unitTransfer q i j)-reducedScore p l t θ q+δ) :
    reducedCandidate p t q := by
  apply reduced_candidate_from_comparison p l t θ q hn hpl hθ hθ' zero δ small
  intro i j
  obtain ⟨ds,v,hl,h⟩ := witness i j
  have hm : mean cs N ≤ mean ds N :=
    div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 ds v hl) (vp v).le
  linarith only [h,mul_nonneg ht.le (sub_nonneg.mpr hm)]

/-- The next row of an exact optimizer is retained whenever each distinct
unit exchange has a genuine greedy-system witness with the indicated
scaled Taylor/phase upper comparison. No assumption of exact discrete
optimality of the approximate quadratic score is needed. -/
theorem greedy_row_rounding {cs : List ℕ} {N k n : ℕ} (opt : Optimal N k cs)
    {t s δ : ℝ} (ht : 0 < t) (hs : 1 ≤ s) (size : (n:ℝ)=s+2)
    (a : Fin n → ℤ) (z : Fin n → ℝ)
    (sum : ∑ i,(a i:ℝ)=∑ i,z i)
    (small : 8*s*(s+1)*δ < 7*s-1)
    (witness : ∀ i j, i≠j → ∃ ds, Valid ds N ∧ ds.length+1=k ∧
      t*(mean ds N-mean cs N) ≤
        halfEnergy (fun h => (unitTransfer a i j h:ℝ)-z h) -
          halfEnergy (fun h => (a h:ℝ)-z h) + 1/(8*s)+δ) :
    ∀ i, a i=⌊z i⌋ ∨ a i=⌈z i⌉ := by
  let x := fun i => (a i:ℝ)-z i
  have hzero : ∑ i,x i=0 := by simp only [x,sum_sub_distrib,sum,sub_self]
  have he (i j : Fin n) (hij : i≠j) :
      halfEnergy (fun h => (unitTransfer a i j h:ℝ)-z h)-halfEnergy x = 1-x i+x j := by
    have h : ∀ l, ((unitTransfer a i j l:ℝ)-z l)^2-(x l)^2 =
        (if l=i then 1-2*x i else 0)+(if l=j then 1+2*x j else 0) := by
      intro l
      by_cases hi : l=i
      · subst l
        simp [unitTransfer,hij,x] <;> ring
      · by_cases hj : l=j
        · subst l
          simp [unitTransfer,hij.symm,x] <;> ring
        · simp [unitTransfer,hi,hj,x]
    have hh := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun l _ => h l)
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hh
    unfold halfEnergy
    linarith only [hh]
  intro i
  apply rounding_of_distance
  apply transfer_rounding x s δ hs size hzero small _ i
  intro j l
  rw [lattice_transfer_energy]
  by_cases hj : j=l
  · subst l
    -- A distinct exchange exists since the row has at least three slots.
    have hn : 2 ≤ n := by
      have h : (2:ℝ) ≤ n := by linarith
      exact_mod_cast h
    obtain ⟨v,hv⟩ : ∃ v : Fin n, v≠j := by
      by_cases h : j=(⟨0,by omega⟩ : Fin n)
      · refine ⟨⟨1,by omega⟩,?_⟩
        rw [h]
        intro e
        have hh := congrArg Fin.val e
        norm_num at hh
      · exact ⟨⟨0,by omega⟩,Ne.symm h⟩
    obtain ⟨ds,v₁,hl,h₁⟩ := witness j v (Ne.symm hv)
    obtain ⟨ds',v₂,hl',h₂⟩ := witness v j hv
    have hm : mean cs N ≤ mean ds N :=
      div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 ds v₁ hl) (vp v₁).le
    have hm' : mean cs N ≤ mean ds' N :=
      div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 ds' v₂ hl') (vp v₂).le
    rw [he j v (Ne.symm hv)] at h₁
    rw [he v j hv] at h₂
    linarith only [h₁,h₂,mul_nonneg ht.le (sub_nonneg.mpr hm),mul_nonneg ht.le (sub_nonneg.mpr hm')]
  · obtain ⟨ds,v,hl,h⟩ := witness j l hj
    have hm : mean cs N ≤ mean ds N :=
      div_le_div_of_nonneg_right (by exact_mod_cast opt.2.2 ds v hl) (vp v).le
    rw [he j l hj] at h
    linarith only [h,mul_nonneg ht.le (sub_nonneg.mpr hm)]

end Coins
