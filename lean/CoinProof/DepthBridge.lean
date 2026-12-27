import CoinProof.DepthVariation

noncomputable section
namespace Coins
open Finset

/-- c 0 is the implicit unit. c k is the endpoint of the first k columns. -/
def rowCoins (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => c (k+1)::rowCoins c k

def actualRatio (c : ℕ → ℕ) (i : ℕ) := (c i:ℝ)/c (i-1)

def actualE (c : ℕ → ℕ) (d : ℕ) (i : ℕ) :=
  (rowCorrections d (rowCoins c (i-1)) (c i)).headD 0

def actualPhase (c : ℕ → ℕ) (j i : ℕ) :=
  layerPhase (j-i-1) (rowCoins c (j-2)) (c (j-1)) (c j)

def actualDigitTerm (c : ℕ → ℕ) (d i : ℕ) (x : ℝ) :=
  -(c i:ℝ)*((actualRatio c i-1)*P x/2+x*actualE c d i)

theorem row_coins_length (c : ℕ → ℕ) (k : ℕ) : (rowCoins c k).length=k := by
  induction k <;> simp_all [rowCoins]

theorem indexed_column (c : ℕ → ℕ) (h₀ : c 0=1) (d m r L : ℕ) :
    approxColumn r (rowCoins c m) (c (m+1)) L (rowCorrections d (rowCoins c m) (c (m+1))) =
      ∑ i : Fin (m+2), if 0 < i.val ∧ m+2-i.val ≤ r then
        actualDigitTerm c d i (layerPhase (m+2-i.val-1) (rowCoins c m) (c (m+1)) L)
      else 0 := by
  induction r generalizing m L with
  | zero =>
    rw [approxColumn]
    symm
    apply sum_eq_zero
    intro i _
    rw [if_neg (by omega)]
  | succ r ih =>
    cases m with
    | zero =>
      simp [Fin.sum_univ_two,actualDigitTerm,actualRatio,actualE,h₀,rowCoins,
        approxColumn,column,layerPhase,rowCorrections]
      ring
    | succ m =>
      rw [Fin.sum_univ_castSucc]
      have hsum : (∑ i : Fin (m+2), if 0 < i.castSucc.val ∧ m+1+2-i.castSucc.val ≤ r+1 then
          actualDigitTerm c d i.castSucc (layerPhase (m+1+2-i.castSucc.val-1)
            (rowCoins c (m+1)) (c (m+1+1)) L) else 0) =
          approxColumn r (rowCoins c m) (c (m+1)) (L%c (m+2))
            (rowCorrections d (rowCoins c m) (c (m+1))) := by
        rw [ih]
        apply sum_congr rfl
        intro i _
        simp only [Fin.coe_castSucc]
        rw [show m+1+2-i.val-1=(m+2-i.val-1)+1 by omega,
          rowCoins,layerPhase]
        split_ifs <;> first | rfl | omega
      rw [hsum]
      simp only [Fin.val_last,show m+1+2-(m+2)=1 by omega,show 0 < m+2 by omega,
        show 1 ≤ r+1 by omega,and_self,if_true,Nat.sub_self,layerPhase]
      rw [rowCoins,approxColumn]
      change _ + approxColumn r _ _ _ (rowCorrections d (rowCoins c m) (c (m+1))) = _
      rw [add_comm]
      rfl

def actualBeta (c : ℕ → ℕ) (ε : ℝ) (j i : ℕ) := (c i:ℝ)/c j/ε^(j-i)

def actualAlpha (c : ℕ → ℕ) (ε : ℝ) (j i : ℕ) :=
  actualBeta c ε j i * ((actualRatio c i-1)*ε)

theorem actual_correction_sum (c : ℕ → ℕ) (h₀ : c 0=1) (d j : ℕ) :
    actualE c d j = ∑ i : Fin j, retainedEntry d
      (fun j i => actualDigitTerm c d i (actualPhase c j i)/c j) j i := by
  match j with
  | 0 => simp [actualE,rowCoins,rowCorrections]
  | 1 => simp [actualE,rowCoins,rowCorrections,retainedEntry]
  | m+2 =>
    change approxColumn d (rowCoins c m) (c (m+1)) (c (m+2))
        (rowCorrections d (rowCoins c m) (c (m+1)))/c (m+2) = _
    rw [indexed_column c h₀,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    unfold retainedEntry
    split <;> simp [actualPhase,div_eq_mul_inv]

theorem actual_smooth_correction (c : ℕ → ℕ) (h₀ : c 0=1) (d : ℕ)
    {ε : ℝ} (he : ε ≠ 0) (j : ℕ) :
    smoothCorrection d ε (actualAlpha c ε) (actualBeta c ε) (actualPhase c) j =
      actualE c d j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [actual_correction_sum c h₀ d j]
    unfold smoothCorrection
    rw [triangularSolve]
    conv_lhs => lhs; unfold retainedSource
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show triangularSolve (retainedMatrix d ε (actualBeta c ε) (actualPhase c))
      (retainedSource d ε (actualAlpha c ε) (actualPhase c)) i = actualE c d i from ih i i.isLt]
    simp only [retainedMatrix,retainedEntry]
    split
    · unfold lowerMultiplier actualAlpha actualBeta actualDigitTerm
      have hp : ε^(j-i.val) = ε^(j-i.val-1)*ε := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j-i.val)]
      rw [hp]
      by_cases hn : (c j:ℝ)=0
      · simp [hn]
      · field_simp
        ring
    · simp

def actualTop (c : ℕ → ℕ) (j : ℕ) : ℝ := ↑(c j / c (j-1))

theorem actual_ratio_split (c : ℕ → ℕ) (hc : ∀ i, 0 < (c i:ℝ)) (j : ℕ) (hj : 1 ≤ j) :
    actualRatio c j = actualTop c j+actualPhase c j (j-1) := by
  unfold actualRatio actualTop actualPhase
  rw [show j-(j-1)-1=0 by omega,layerPhase]
  exact frac_eq (hc _) _

theorem actual_row_sum (c : ℕ → ℕ) (h₀ : c 0=1) (d k : ℕ) :
    rowApproxMean d (rowCoins c k) (c (k+1)) =
      ∑ j ∈ Icc 1 (k+1), ((actualRatio c j-1)/2+actualE c d j) := by
  induction k with
  | zero =>
    simp [rowApproxMean,actualRatio,actualE,h₀,rowCoins,rowCorrections,ratioSum]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1+1),← ih]
    unfold rowApproxMean
    rw [rowCoins,ratioSum,rowCorrections,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    simp only [actualE,actualRatio,Nat.add_sub_cancel,rowCoins,rowCorrections,List.headD_cons]
    ring

theorem actual_smooth_cost (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    (d k : ℕ) {T : ℝ} (ht : 0 < T) :
    smoothCost d (k+1) T⁻¹ (actualTop c) (actualAlpha c T⁻¹) (actualBeta c T⁻¹) (actualPhase c) =
      T^(d-1)*rowApproxMean d (rowCoins c k) (c (k+1)) := by
  rw [smoothCost,actual_row_sum c h₀,inv_pow,div_inv_eq_mul,mul_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [actual_smooth_correction c h₀ d (inv_ne_zero ht.ne'),actual_ratio_split c hc j (mem_Icc.mp hj).1]

theorem valid_row_coordinates {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    ∃ c : ℕ → ℕ, c 0=1 ∧ (∀ i, 0 < (c i:ℝ)) ∧ rowCoins c cs.length=cs ∧ c (cs.length+1)=n := by
  induction cs generalizing n with
  | nil =>
    have hn := vp v
    exact ⟨fun i => if i=0 then 1 else n,by simp,fun i => by dsimp only; split <;> simp [hn],rfl,rfl⟩
  | cons a cs ih =>
    obtain ⟨c,h₀,hc,hr,he⟩ := ih (valid_up v.2.2 (Nat.sub_le a 1))
    let c' := Function.update c (cs.length+2) n
    have eq (i : ℕ) (hi : i ≤ cs.length+1) : c' i=c i :=
      Function.update_of_ne (by omega) _ _
    have same (k : ℕ) (hk : k ≤ cs.length+1) : rowCoins c' k=rowCoins c k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [rowCoins,rowCoins,eq _ hk,ih (by omega)]
    refine ⟨c',(eq 0 (by omega)).trans h₀,?_,?_,?_⟩
    · intro i
      by_cases h : i=cs.length+2
      · subst i; simpa only [c',Function.update_self] using vp v
      · simpa only [c',Function.update_of_ne h] using hc i
    · rw [List.length_cons,same _ le_rfl,rowCoins,he,hr]
    · simp [c']

theorem greedy_smooth_expansion (d : ℕ) (hd : 1 ≤ d) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hD : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) :
    ∃ c : ℕ → ℕ, c 0=1 ∧ (∀ i, 0 < (c i:ℝ)) ∧ rowCoins c cs.length=cs ∧ c (cs.length+1)=n ∧
      |T^(d-1)*mean cs n-
        (smoothCost d (cs.length+1) T⁻¹ (actualTop c) (actualAlpha c T⁻¹)
          (actualBeta c T⁻¹) (actualPhase c)-phaseHalfSum d cs n/T+
          (sumK d T cs n-phaseHalfSum (d+1) cs n)/T^2)| ≤
        (layersCap d cs.length+expansionCap d D cs.length)/T^3 := by
  obtain ⟨c,h₀,hc,hr,he⟩ := valid_row_coordinates v
  refine ⟨c,h₀,hc,hr,he,?_⟩
  rw [actual_smooth_cost c h₀ hc d cs.length (by linarith : 0 < T),hr,he]
  exact greedy_two_layer_expansion d hd ht hD v b

end Coins
