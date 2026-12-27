import CoinProof.ReducedList
import CoinProof.Refined

noncomputable section
namespace Coins
open Finset

theorem priority_phase_loss (r x θ v : ℝ) (hr : 2 ≤ r) (ha : 0 ≤ θ)
    (hb : θ ≤ 1) (hv : |v| ≤ 1) (hz : ∃ z : ℤ, v=z) :
    phaseMaximum r x - phaseMaximum r (x+θ*v) ≤ P θ/2 := by
  obtain ⟨z,rfl⟩ := hz
  let a := x-r/2
  let b := x+θ*z-r/2
  have h : intDistance b-intDistance a ≤ θ := by
    refine (le_abs_self _).trans ((intDistance_lipschitz b a).trans ?_)
    rw [show b-a=θ*z by unfold a b; ring,abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha hv
  have h' : intDistance b-intDistance a ≤ 1-θ := by
    rw [← intDistance_translate a z]
    refine (le_abs_self _).trans ((intDistance_lipschitz b _).trans ?_)
    rw [show b-(a+z)= -((1-θ)*z) by unfold a b; ring,abs_neg,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hb)]
    exact mul_le_of_le_one_right (by linarith) hv
  have hp : 0 ≤ P θ := mul_nonneg ha (by linarith : 0 ≤ 1-θ)
  have he : intDistance b^2-intDistance a^2 ≤ P θ := by
    rcases le_total (intDistance a) (intDistance b) with hab|hab
    · exact circle_square_shift _ _ θ (abs_sub_round _) h h' hab
    · exact (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) hab 2)).trans hp
  change r/4-intDistance a^2/r-(r/4-intDistance b^2/r) ≤ _
  rw [sub_sub_sub_cancel_left,← sub_div,div_le_iff₀ (by linarith : 0 < r)]
  nlinarith

variable {n : ℕ}

def endpointFlag (p l i : Fin n) : ℤ := if i=p ∨ i=l then 1 else 0
def adjustedDigit (p : Fin n) (q : Fin n → ℤ) (i : Fin n) := q i - if i=p then 1 else 0

def PriorityOrder (p l : Fin n) (q : Fin n → ℤ) : Prop :=
  ∀ i j, 2*adjustedDigit p q i + endpointFlag p l i ≤
    2*adjustedDigit p q j + endpointFlag p l j + 2

private theorem flag_eq (p l i : Fin n) (hp : p ≠ l) :
    (endpointFlag p l i : ℝ) = (if i=p then 1 else 0)+(if l=i then 1 else 0) := by
  by_cases h : i=p
  · subst i; simp [endpointFlag,hp.symm]
  · simp [endpointFlag,h,eq_comm (a := l) (b := i)]

private theorem digit_linear (p l i : Fin n) (hp : p ≠ l) (q : Fin n → ℤ) (t θ : ℝ) :
    θ*rowCenter p t θ q i-P θ*((if p=i then 1 else 0)-(if l=i then 1 else 0))/2 =
    θ*((adjustedDigit p q i:ℝ)+θ-t)+P θ*(endpointFlag p l i:ℝ)/2 := by
  rw [flag_eq p l i hp]
  by_cases h : i=p <;> simp [rowCenter,adjustedDigit,h,Ne.symm,P] <;> ring

theorem priority_of_comparison (p l : Fin n) (hp : p ≠ l) (hn : 4 ≤ n)
    (q : Fin n → ℤ) (t θ : ℝ) (ha : 1/8 ≤ θ) (hb : θ ≤ 7/8)
    (cmp : ∀ i j, reducedScore p l t θ q <
      reducedScore p l t θ (unitTransfer q i j)+1/128) :
    PriorityOrder p l q := by
  intro i j
  by_contra bad
  have hij : i ≠ j := by intro e; subst j; omega
  let v := endpointFlag p l i - endpointFlag p l j
  let d := adjustedDigit p q i - adjustedDigit p q j
  have hv : -1 ≤ v ∧ v ≤ 1 := by unfold v endpointFlag; split_ifs <;> omega
  have hv' : |(v:ℝ)| ≤ 1 := by exact_mod_cast (abs_le.mpr hv : |v| ≤ 1)
  have hd : 3 ≤ 2*d+v := by unfold d v; omega
  have hpθ : 1/16 ≤ P θ := by unfold P; nlinarith
  have drop : P θ/2 ≤ θ*((d:ℝ)-1)+P θ*(v:ℝ)/2 := by
    rcases show v=1 ∨ v ≤ 0 by omega with h|h
    · have h₁ : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      rw [h,Int.cast_one]
      nlinarith
    · have h₂ : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      have h₃ := (abs_le.mp hv').1
      have h₄ : P θ ≤ θ := by unfold P; nlinarith
      nlinarith only [h₄,mul_nonneg (by linarith : 0 ≤ θ) (sub_nonneg.mpr h₂),
        mul_nonneg (by linarith : 0 ≤ P θ) (sub_nonneg.mpr h₃)]
  let S := reducedArgument p l t θ q
  let z := 1-q i+q j
  have arg : reducedArgument p l t θ (unitTransfer q i j)=S+θ*(v:ℝ)+z := by
    have e := transfer_argument p l t θ q i j hij
    unfold v S z
    rw [Int.cast_sub,flag_eq p l i hp,flag_eq p l j hp]
    linarith only [e]
  have hr : 2 ≤ (n:ℝ)-2 := by linarith [show (4:ℝ) ≤ n by exact_mod_cast hn]
  have loss := priority_phase_loss _ S θ v hr (by linarith) (by linarith) hv' ⟨v,rfl⟩
  have eq : reducedScore p l t θ (unitTransfer q i j)-reducedScore p l t θ q =
      -(θ*((d:ℝ)-1)+P θ*(v:ℝ)/2) +
      (phaseMaximum ((n:ℝ)-2) S-phaseMaximum ((n:ℝ)-2) (S+θ*(v:ℝ)))/2 := by
    unfold reducedScore
    rw [arg,phaseMaximum_translate,transfer_center,transfer_center,
      sub_eq_iff_eq_add.mp (transfer_energy p t θ q i j hij)]
    unfold d v S
    rw [Int.cast_sub,Int.cast_sub]
    linear_combination digit_linear p l j hp q t θ - digit_linear p l i hp q t θ
  linarith only [cmp i j,eq,loss,drop,hpθ]

/-- The nonzero remainder is one plus the number of raised middle entries. -/
def PriorityPattern (p l : Fin n) (q : Fin n → ℤ) : Prop :=
  ∃ h : ℤ,
    ((∑ i, q i) = n*h ∧ ((∀ i, q i=h) ∨
      (∀ i, q i=h+(if i=p then 1 else 0)-(if i=l then 1 else 0)))) ∨
    (∃ s : Finset (Fin n), p ∉ s ∧ l ∉ s ∧ s.card+1 < n ∧
      (∑ i, q i) = n*h+(s.card:ℤ)+1 ∧
      ∀ i, q i=h+(if i=p then 1 else 0)+(if i ∈ s then 1 else 0))

theorem priority_classification (p l : Fin n) (hp : p ≠ l) (q : Fin n → ℤ)
    (ord : PriorityOrder p l q) : PriorityPattern p l q := by
  have ends : q l ≤ q p ∧ q p ≤ q l+2 := by
    have a := ord p l
    have b := ord l p
    simp [adjustedDigit,endpointFlag,hp,hp.symm] at a b
    omega
  have mid (i : Fin n) (hi : i ≠ p) (hj : i ≠ l) :
      q l ≤ q i ∧ q i ≤ q l+1 ∧ q p-1 ≤ q i ∧ q i ≤ q p := by
    have a := ord p i
    have b := ord i p
    have c := ord l i
    have d := ord i l
    simp [adjustedDigit,endpointFlag,hi,hj,hp,hp.symm] at a b c d
    omega
  rcases show q p=q l ∨ q p=q l+2 ∨ q p=q l+1 by omega with e|e|e
  · have eq (i : Fin n) : q i=q l := by
      by_cases a : i=p
      · exact a ▸ e
      by_cases b : i=l
      · rw [b]
      exact le_antisymm ((mid i a b).2.2.2.trans_eq e) (mid i a b).1
    exact ⟨q l,Or.inl ⟨by simp [eq],Or.inl eq⟩⟩
  · let h := q l+1
    have eq (i : Fin n) : q i=h+(if i=p then 1 else 0)-(if i=l then 1 else 0) := by
      by_cases a : i=p
      · subst i; simp [h,hp,e]; ring
      by_cases b : i=l
      · subst i; simp [h,hp.symm]
      have := mid i a b
      simp only [if_neg a,if_neg b,h]
      omega
    refine ⟨h,Or.inl ⟨?_,Or.inr eq⟩⟩
    simp only [eq,sum_sub_distrib,sum_add_distrib]
    simp
  · let s := univ.filter (fun i => i ≠ p ∧ i ≠ l ∧ q i=q l+1)
    have a : p ∉ s := by simp [s]
    have b : l ∉ s := by simp [s]
    have size : (insert p (insert l s)).card ≤ n := by
      simpa using card_le_univ (insert p (insert l s))
    rw [card_insert_of_notMem (by simp [hp,a]),card_insert_of_notMem b] at size
    have eq (i : Fin n) : q i=q l+(if i=p then 1 else 0)+(if i ∈ s then 1 else 0) := by
      by_cases c : i=p
      · subst i; simp [a,e]
      by_cases d : i=l
      · subst i; simp [b,hp.symm]
      have := mid i c d
      simp [s,c,d]
      split <;> omega
    refine ⟨q l,Or.inr ⟨s,a,b,by omega,?_,eq⟩⟩
    calc
      _ = ∑ i, (q l+(if i=p then (1:ℤ) else 0)+(if i ∈ s then 1 else 0)) :=
        sum_congr rfl fun i _ => eq i
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← sum_filter (p := fun i => i ∈ s)]
        simp
        <;> ring

end Coins
