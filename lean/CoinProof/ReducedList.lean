import CoinProof.PhaseCenters
import CoinProof.Variational

noncomputable section
namespace Coins
open Finset

def phaseMaximum (r x : ℝ) := r/4-intDistance (x-r/2)^2/r

theorem intDistance_lipschitz (x y : ℝ) : |intDistance x-intDistance y| ≤ |x-y| := by
  have step (a b : ℝ) : intDistance a-intDistance b ≤ |a-b| := by
    obtain ⟨z,hz⟩ := (intDistance_spec b).1
    have hu := (intDistance_spec a).2 z
    rw [hz] 
    linarith only [hu,abs_sub_le a b (z:ℝ)]
  exact abs_le.mpr ⟨by linarith only [step y x,abs_sub_comm y x], step x y⟩

theorem intDistance_translate (x : ℝ) (z : ℤ) :
    intDistance (x+z) = intDistance x := by
  obtain ⟨a,ha⟩ := (intDistance_spec x).1
  obtain ⟨b,hb⟩ := (intDistance_spec (x+z)).1
  apply le_antisymm
  · have h := (intDistance_spec (x+z)).2 (a+z)
    rw [Int.cast_add,show x+(z:ℝ)-(a+z:ℝ)=x-a by ring,← ha] at h
    exact h
  · have h := (intDistance_spec x).2 (b-z)
    rw [Int.cast_sub,show x-((b:ℝ)-z)=x+z-b by ring,← hb] at h
    exact h

theorem phaseMaximum_translate (r x : ℝ) (z : ℤ) :
    phaseMaximum r (x+z) = phaseMaximum r x := by
  unfold phaseMaximum
  rw [show x+(z:ℝ)-r/2=x-r/2+z by ring,intDistance_translate]

theorem phaseMaximum_lipschitz {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |phaseMaximum r x-phaseMaximum r y| ≤ |x-y|/r := by
  let a := intDistance (x-r/2)
  let b := intDistance (y-r/2)
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have ha' : a ≤ 1/2 := abs_sub_round _
  have hb' : b ≤ 1/2 := abs_sub_round _
  have h := intDistance_lipschitz (x-r/2) (y-r/2)
  rw [show x-r/2-(y-r/2)=x-y by ring] at h
  change |a-b| ≤ |x-y| at h
  change |r/4-a^2/r-(r/4-b^2/r)| ≤ _
  rw [show r/4-a^2/r-(r/4-b^2/r)= (b-a)*(b+a)/r by ring,
    abs_div,abs_of_pos hr,abs_mul,abs_of_nonneg (add_nonneg hb ha),abs_sub_comm b a]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans h) hr.le

def rowCenter {n : ℕ} (p : Fin n) (t θ : ℝ) (q : Fin n → ℤ) (i : Fin n) :=
  (q i:ℝ)+(if i=p then 0 else θ)-t

def unitTransfer {n : ℕ} (q : Fin n → ℤ) (i j : Fin n) (l : Fin n) :=
  q l-(if l=i then 1 else 0)+(if l=j then 1 else 0)

def halfEnergy {n : ℕ} (y : Fin n → ℝ) := (∑ i, (y i)^2)/2

def reducedArgument {n : ℕ} (p l : Fin n) (t θ : ℝ) (q : Fin n → ℤ) :=
  t*((n:ℝ)-1)*θ+halfEnergy (rowCenter p t θ q)-θ*rowCenter p t θ q l

def reducedScore {n : ℕ} (p l : Fin n) (t θ : ℝ) (q : Fin n → ℤ) :=
  θ*halfEnergy (rowCenter p t θ q)-
    P θ*(rowCenter p t θ q p-rowCenter p t θ q l-((n:ℝ)-1))/2+
    ((n:ℝ)-2)*θ*P θ/2-phaseMaximum ((n:ℝ)-2) (reducedArgument p l t θ q)/2

theorem transfer_preserves_sum {n : ℕ} (q : Fin n → ℤ) (i j : Fin n) :
    ∑ l, unitTransfer q i j l = ∑ l, q l := by
  simp [unitTransfer,sum_add_distrib,sum_sub_distrib]

theorem transfer_center {n : ℕ} (p : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (i j l : Fin n) :
    rowCenter p t θ (unitTransfer q i j) l =
      rowCenter p t θ q l-(if l=i then 1 else 0)+(if l=j then 1 else 0) := by
  by_cases hi : l=i <;> by_cases hj : l=j <;> simp [rowCenter,unitTransfer,hi,hj] <;> ring

theorem transfer_energy {n : ℕ} (p : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (i j : Fin n) (hij : i ≠ j) :
    halfEnergy (rowCenter p t θ (unitTransfer q i j)) -
      halfEnergy (rowCenter p t θ q) =
      1-rowCenter p t θ q i+rowCenter p t θ q j := by
  let y := rowCenter p t θ q
  have h : ∀ l, (rowCenter p t θ (unitTransfer q i j) l)^2-(y l)^2 =
      (if l=i then 1-2*y i else 0)+(if l=j then 1+2*y j else 0) := by
    intro l
    rw [transfer_center]
    by_cases hi : l=i
    · subst l
      simp [hij,y] <;> ring
    · by_cases hj : l=j
      · subst l
        simp [hij.symm,y] <;> ring
      · simp [hi,hj,y]
  have hs := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun l _ => h l)
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hs
  unfold halfEnergy
  change (∑ l, (rowCenter p t θ (unitTransfer q i j) l)^2)/2 -
    (∑ l, (y l)^2)/2 = _
  linarith only [hs]

/-- At fixed sum a transfer changes the argument modulo an integer only
through the membership of its positions in the two endpoints. -/
theorem transfer_argument {n : ℕ} (p l : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (i j : Fin n) (hij : i ≠ j) :
    reducedArgument p l t θ (unitTransfer q i j)-reducedArgument p l t θ q =
      ((1-q i+q j:ℤ):ℝ)+θ*((if i=p then 1 else 0)-(if j=p then 1 else 0)+
        (if l=i then 1 else 0)-(if l=j then 1 else 0)) := by
  unfold reducedArgument
  rw [transfer_center]
  have h := transfer_energy p t θ q i j hij
  push_cast
  by_cases hi : i=p <;> by_cases hj : j=p <;> by_cases hl : l=i <;> by_cases hk : l=j <;>
    simp [rowCenter,hi,hj,hl,hk] at h ⊢ <;> linarith only [h]

set_option maxHeartbeats 2000000 in
theorem transfer_score_gap {n : ℕ} (p l : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (hn : 3 ≤ n) (hpl : p ≠ l) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (i j : Fin n) (hd : 2 ≤ rowCenter p t θ q i-rowCenter p t θ q j) :
    reducedScore p l t θ (unitTransfer q i j) - reducedScore p l t θ q ≤ -θ^2/2 := by
  have hij : i ≠ j := by intro e; subst j; linarith
  have hr : 1 ≤ (n:ℝ)-2 := by linarith [show (3:ℝ) ≤ n by exact_mod_cast hn]
  have hp : 0 ≤ P θ := mul_nonneg hθ (sub_nonneg.mpr hθ')
  let z : ℤ := 1-q i+q j
  let S := reducedArgument p l t θ q
  let v : ℝ := (if i=p then 1 else 0)-(if j=p then 1 else 0)+
    (if l=i then 1 else 0)-(if l=j then 1 else 0)
  have harg : reducedArgument p l t θ (unitTransfer q i j)=S+θ*v+z := by
    have h := transfer_argument p l t θ q i j hij
    change _-S = (z:ℝ)+θ*v at h
    linarith
  have hperiod : |phaseMaximum ((n:ℝ)-2) (reducedArgument p l t θ (unitTransfer q i j))-
        phaseMaximum ((n:ℝ)-2) S| ≤ |θ*v|/((n:ℝ)-2) := by
    rw [harg,phaseMaximum_translate]
    have h := phaseMaximum_lipschitz (by linarith : 0 < (n:ℝ)-2) (S+θ*v) S
    simpa only [add_sub_cancel_left] using h
  have henergy := transfer_energy p t θ q i j hij
  have hE : θ*(halfEnergy (rowCenter p t θ (unitTransfer q i j))-
        halfEnergy (rowCenter p t θ q)) ≤ -θ := by
    rw [henergy]
    nlinarith only [mul_nonneg hθ (show 0 ≤ rowCenter p t θ q i-rowCenter p t θ q j-2 by linarith)]
  have he := (abs_le.mp hperiod).1
  have hlin : reducedScore p l t θ (unitTransfer q i j)-reducedScore p l t θ q =
      θ*(halfEnergy (rowCenter p t θ (unitTransfer q i j))-halfEnergy (rowCenter p t θ q)) -
      P θ*((-(if p=i then 1 else 0)+(if p=j then 1 else 0))-
        (-(if l=i then 1 else 0)+(if l=j then 1 else 0)))/2 -
      (phaseMaximum ((n:ℝ)-2) (reducedArgument p l t θ (unitTransfer q i j))-
        phaseMaximum ((n:ℝ)-2) S)/2 := by
    unfold reducedScore
    rw [transfer_center,transfer_center]
    unfold S
    ring
  rw [hlin]
  have hb : θ/((n:ℝ)-2) ≤ θ := div_le_self hθ hr
  have hs : θ^2/2 ≤ θ := by nlinarith only [mul_nonneg hθ (sub_nonneg.mpr hθ'),hθ]
  let w : ℝ := (-(if p=i then 1 else 0)+(if p=j then 1 else 0))-
    (-(if l=i then 1 else 0)+(if l=j then 1 else 0))
  change θ*(halfEnergy (rowCenter p t θ (unitTransfer q i j))-halfEnergy (rowCenter p t θ q))-P θ*w/2-
    (phaseMaximum ((n:ℝ)-2) (reducedArgument p l t θ (unitTransfer q i j))-
      phaseMaximum ((n:ℝ)-2) S)/2 ≤ -θ^2/2
  have comb : (v=0 ∧ -2 ≤ w) ∨ (|v|≤1 ∧ -1 ≤ w) := by
    by_cases hi : i=p <;> by_cases hj : j=p <;> by_cases hl : l=i <;> by_cases hk : l=j
    all_goals
      first
      | exact (hij (hi.trans hj.symm)).elim
      | exact (hij (hl.symm.trans hk)).elim
      | exact (hpl (hi.symm.trans hl.symm)).elim
      | exact (hpl (hj.symm.trans hk.symm)).elim
      | have hpi : (p=i) ↔ (i=p) := eq_comm
        have hpj : (p=j) ↔ (j=p) := eq_comm
        simp only [v,w,hpi,hpj]
        norm_num [hi,hj,hl,hk,hpl,hpl.symm,hij,hij.symm]
  rcases comb with ⟨hv,hw⟩|⟨hv,hw⟩
  · rw [hv,mul_zero,abs_zero,zero_div,neg_zero] at he
    have hh := mul_le_mul_of_nonneg_left hw hp
    unfold P at hp hh ⊢
    linarith only [hE,he,hh,hs,hp,sq_nonneg θ]
  · have hh : |θ*v|/((n:ℝ)-2) ≤ θ := by
      rw [abs_mul,abs_of_nonneg hθ]
      exact (div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hv hθ] : θ*|v|≤θ)
        (by linarith : 0 ≤ (n:ℝ)-2)).trans hb
    have hh' := mul_le_mul_of_nonneg_left hw hp
    unfold P at hp hh' ⊢
    linarith only [hE,he,hh,hh']



/-- A common strict comparison gap excludes every unbalanced center,
including all ties. The comparison hypothesis must come from the integer
realization and cost estimates for genuine greedy optimizers. -/
theorem reduced_diameter {n : ℕ} (p l : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (hn : 3 ≤ n) (hpl : p ≠ l) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (δ : ℝ) (small : δ < θ^2/2)
    (compare : ∀ i j, reducedScore p l t θ q ≤ reducedScore p l t θ (unitTransfer q i j)+δ) :
    ∀ i j, rowCenter p t θ q i-rowCenter p t θ q j < 2 := by
  intro i j
  by_contra! h
  linarith only [transfer_score_gap p l t θ q hn hpl hθ hθ' i j h,compare i j,small]


/-- The arithmetic list in the paper: fix the first quotient, and use only
the two adjacent values to the mean of the other integer quotients. -/
def reducedCandidate {n : ℕ} (p : Fin n) (t : ℝ) (q : Fin n → ℤ) :=
  |(q p:ℝ)-t| < 2 ∧
  ∀ i, i ≠ p →
    q i = (∑ j ∈ univ.erase p, q j)/((n:ℤ)-1) ∨
    q i = (∑ j ∈ univ.erase p, q j)/((n:ℤ)-1)+1

theorem balanced_integer_mean {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℤ)
    (hs : s.Nonempty) (bal : ∀ i ∈ s, ∀ j ∈ s, q i ≤ q j+1) :
    ∀ i ∈ s, q i = (∑ j ∈ s,q j)/(s.card:ℤ) ∨
      q i = (∑ j ∈ s,q j)/(s.card:ℤ)+1 := by
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s q hs
  have hp : (0:ℤ) < s.card := by exact_mod_cast hs.card_pos
  have h₁ : ∀ j ∈ s, q a ≤ q j := hmin
  have h₂ : ∀ j ∈ s, q j ≤ q a+1 := fun j hj => bal j hj a ha
  have hlo := sum_le_sum (f := fun _ => q a) (g := q) h₁
  rw [sum_const,nsmul_eq_mul] at hlo
  have hup := sum_le_sum (f := q) (g := fun j => q a+1) h₂
  rw [sum_const,nsmul_eq_mul] at hup
  let Q := ∑ j ∈ s,q j
  let M : ℤ := s.card
  change M*q a ≤ Q at hlo
  change Q ≤ M*(q a+1) at hup
  have hdiv := Int.emod_add_mul_ediv Q M
  have hr := Int.emod_nonneg Q hp.ne'
  have hr' := Int.emod_lt_of_pos Q hp
  have hlow : q a ≤ Q/M := by
    by_contra! h
    have hh : Q/M+1 ≤ q a := by omega
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,hlo,hdiv,hr']
  have hu : Q/M ≤ q a+1 := by
    by_contra! h
    have hh : q a+2 ≤ Q/M := by omega
    have hh' := mul_le_mul_of_nonneg_left hh hp.le
    linarith only [hh',hup,hdiv,hr,hp]
  intro i hi
  change q i=Q/M ∨ q i=Q/M+1
  have hq := h₂ i hi
  have hq' := h₁ i hi
  by_cases he : Q/M=q a
  · omega
  · have eq : Q/M=q a+1 := by omega
    have maxsum : Q=M*(q a+1) := by
      rw [eq] at hdiv
      linarith only [hdiv,hup,hr]
    have allmax : q a+1 ≤ q i := by
      by_contra! h
      have hh : q i < q a+1 := h
      have strict : (∑ j ∈ s,q j) < ∑ j ∈ s,(q a+1) :=
        sum_lt_sum h₂ ⟨i,hi,hh⟩
      rw [sum_const,nsmul_eq_mul] at strict
      change Q < M*(q a+1) at strict
      omega
    omega

theorem reduced_candidate_of_diameter {n : ℕ} (p : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (hn : 3 ≤ n) (zero : ∑ i,rowCenter p t θ q i = 0)
    (diam : ∀ i j,rowCenter p t θ q i-rowCenter p t θ q j < 2) :
    reducedCandidate p t q := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let y := rowCenter p t θ q
  have upper : y p < 2 := by
    by_contra! h
    have hh : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ y j := by
      intro j _
      linarith only [h,diam p j]
    have hs : (∑ j ∈ (univ : Finset (Fin n)), (0:ℝ)) < ∑ j ∈ univ,y j :=
      sum_lt_sum hh ⟨p,mem_univ _,by linarith⟩
    simp [y,zero] at hs
  have lower : -2 < y p := by
    by_contra! h
    have hh : ∀ j ∈ (univ : Finset (Fin n)), y j ≤ 0 := by
      intro j _
      linarith only [h,diam j p]
    have hs : (∑ j ∈ (univ : Finset (Fin n)), y j) < ∑ j ∈ univ,(0:ℝ) :=
      sum_lt_sum hh ⟨p,mem_univ _,by linarith⟩
    simp [y,zero] at hs
  refine ⟨abs_lt.mpr ⟨by simpa [y,rowCenter] using lower,by simpa [y,rowCenter] using upper⟩,?_⟩
  let s := (univ : Finset (Fin n)).erase p
  have hc : s.card = n-1 := by simp [s]
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have bal : ∀ i ∈ s, ∀ j ∈ s, q i ≤ q j+1 := by
    intro i hi j hj
    have hi' : i ≠ p := (mem_erase.mp hi).1
    have hj' : j ≠ p := (mem_erase.mp hj).1
    have h := diam i j
    simp [rowCenter,hi',hj'] at h
    have h' : (q i:ℝ) < (q j:ℝ)+2 := by linarith
    have h'' : q i < q j+2 := by exact_mod_cast h'
    omega
  intro i hi
  have h := balanced_integer_mean s q hs bal i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have he : (s.card:ℤ) = (n:ℤ)-1 := by rw [hc]; omega
  rw [he] at h
  exact h

theorem reduced_candidate_from_comparison {n : ℕ} (p l : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (hn : 3 ≤ n) (hpl : p ≠ l) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (zero : ∑ i,rowCenter p t θ q i = 0) (δ : ℝ) (small : δ < θ^2/2)
    (compare : ∀ i j, reducedScore p l t θ q ≤ reducedScore p l t θ (unitTransfer q i j)+δ) :
    reducedCandidate p t q :=
  reduced_candidate_of_diameter p t θ q hn zero (reduced_diameter p l t θ q hn hpl hθ hθ' δ small compare)


theorem center_sum_zero {n : ℕ} (p : Fin n) (t θ : ℝ) (q : Fin n → ℤ)
    (h : (∑ i, (q i:ℝ))+((n:ℝ)-1)*θ=(n:ℝ)*t) :
    ∑ i,rowCenter p t θ q i = 0 := by
  have he : ∀ i : Fin n, rowCenter p t θ q i =
      (q i:ℝ)+θ-t-(if i=p then θ else 0) := by
    intro i
    by_cases hi : i=p <;> simp [rowCenter,hi] <;> ring
  simp_rw [he]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true]
  linarith

theorem first_quotient_four (q : ℤ) (t : ℝ) (h : |(q:ℝ)-t| < 2) :
    q = ⌊t⌋-1 ∨ q = ⌊t⌋ ∨ q = ⌊t⌋+1 ∨ q = ⌊t⌋+2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hf := Int.floor_le t
  have ht := Int.lt_floor_add_one t
  have a : (⌊t⌋:ℝ)-2 < q := by linarith
  have b : (q:ℝ) < (⌊t⌋:ℝ)+3 := by linarith
  have a' : ⌊t⌋-2 < q := by exact_mod_cast a
  have b' : q < ⌊t⌋+3 := by exact_mod_cast b
  omega

theorem balanced_squares {ι : Type*} (s : Finset ι) (q : ι → ℤ) (a : ℤ)
    (bal : ∀ i ∈ s, q i=a ∨ q i=a+1) :
    (∑ i ∈ s,(q i:ℝ)^2) =
      (2*(a:ℝ)+1)*(∑ i ∈ s,(q i:ℝ))-(s.card:ℝ)*(a:ℝ)*(a+1) := by
  have he : ∀ i ∈ s, (q i:ℝ)^2 = (2*(a:ℝ)+1)*(q i:ℝ)-(a:ℝ)*(a+1) := by
    intro i hi
    rcases bal i hi with h|h <;> rw [h] <;> push_cast <;> ring
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

/-- At fixed first quotient and total quotient sum the balanced rows all
have the same quadratic energy. Only the last quotient can change J. -/
theorem balanced_score_equal {n : ℕ} (p l : Fin n) (t θ : ℝ) (q q' : Fin n → ℤ)
    (a : ℤ) (head : q p=q' p) (last : q l=q' l)
    (sum : ∑ i, q i = ∑ i,q' i)
    (h : ∀ i, i≠p → q i=a ∨ q i=a+1)
    (h' : ∀ i, i≠p → q' i=a ∨ q' i=a+1) :
    reducedScore p l t θ q = reducedScore p l t θ q' := by
  let s := (univ : Finset (Fin n)).erase p
  have hsum : ∑ i ∈ s,(q i:ℝ) = ∑ i ∈ s,(q' i:ℝ) := by
    have e₁ := Finset.sum_erase_add (s := (univ : Finset (Fin n))) q (mem_univ p)
    have e₂ := Finset.sum_erase_add (s := (univ : Finset (Fin n))) q' (mem_univ p)
    have eq : ∑ i ∈ s,q i = ∑ i ∈ s,q' i := by
      change (∑ i ∈ s,q i)+q p = ∑ i,q i at e₁
      change (∑ i ∈ s,q' i)+q' p = ∑ i,q' i at e₂
      omega
    exact_mod_cast eq
  have sq : (∑ i ∈ s,(q i:ℝ)^2) = ∑ i ∈ s,(q' i:ℝ)^2 := by
    rw [balanced_squares s q a (fun i hi => h i (mem_erase.mp hi).1),
      balanced_squares s q' a (fun i hi => h' i (mem_erase.mp hi).1),hsum]
  have sumE (u : Fin n → ℤ) :
      ∑ i ∈ s,(rowCenter p t θ u i)^2 =
        (∑ i ∈ s,(u i:ℝ)^2)+2*(θ-t)*(∑ i ∈ s,(u i:ℝ))+
          (s.card:ℝ)*(θ-t)^2 := by
    have he : ∀ i ∈ s, (rowCenter p t θ u i)^2 =
        (u i:ℝ)^2+2*(θ-t)*(u i:ℝ)+(θ-t)^2 := by
      intro i hi
      simp only [rowCenter,if_neg (mem_erase.mp hi).1]
      ring
    rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have he : halfEnergy (rowCenter p t θ q) = halfEnergy (rowCenter p t θ q') := by
    have e₁ := Finset.sum_erase_add (s := (univ : Finset (Fin n)))
      (fun i => (rowCenter p t θ q i)^2) (mem_univ p)
    have e₂ := Finset.sum_erase_add (s := (univ : Finset (Fin n)))
      (fun i => (rowCenter p t θ q' i)^2) (mem_univ p)
    change (∑ i ∈ s,(rowCenter p t θ q i)^2)+(rowCenter p t θ q p)^2 =
      ∑ i,(rowCenter p t θ q i)^2 at e₁
    change (∑ i ∈ s,(rowCenter p t θ q' i)^2)+(rowCenter p t θ q' p)^2 =
      ∑ i,(rowCenter p t θ q' i)^2 at e₂
    rw [sumE q,sq,hsum,← sumE q',show rowCenter p t θ q p=rowCenter p t θ q' p by simp [rowCenter,head]] at e₁
    unfold halfEnergy
    linarith
  unfold reducedScore reducedArgument
  rw [he,show rowCenter p t θ q p=rowCenter p t θ q' p by simp [rowCenter,head],
    show rowCenter p t θ q l=rowCenter p t θ q' l by simp [rowCenter,last]]

end Coins
