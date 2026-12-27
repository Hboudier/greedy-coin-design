import CoinProof.DepthBridge

noncomputable section
namespace Coins
open Finset

/-- Remainder after r divisions of column j, starting at c (j-1). -/
def passedAmount (c : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => c j
  | r+1 => passedAmount c j r % c (j-r-1)

def prescribedDigits (c : ℕ → ℕ) (j r : ℕ) : ℝ :=
  ↑(passedAmount c j (r-1) / c (j-r))

def actualActive (c : ℕ → ℕ) (d j : ℕ) := actualPhase c j (j-d)

private theorem phase_after_pass (c : ℕ → ℕ) (j r : ℕ) (hr : r+2 ≤ j) :
    layerPhase r (rowCoins c (j-2)) (c (j-1)) (c j) =
      frac (c (j-r-1)) (passedAmount c j r) := by
  suffices H : ∀ s ≤ r, layerPhase (r-s) (rowCoins c (j-s-2))
      (c (j-s-1)) (passedAmount c j s) =
      layerPhase r (rowCoins c (j-2)) (c (j-1)) (c j) by
    simpa [layerPhase] using (H r le_rfl).symm
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← ih (by omega),show r-s=r-(s+1)+1 by omega,
      show j-s-2=(j-(s+1)-2)+1 by omega,rowCoins,layerPhase,passedAmount]
    rw [show j-(s+1)-2+1=j-(s+1)-1 by omega]

theorem actual_phase_remainder (c : ℕ → ℕ) (h₀ : c 0=1) (j i : ℕ) (hi : i < j) :
    actualPhase c j i = (passedAmount c j (j-i):ℝ)/c i := by
  by_cases h : i=0
  · subst i
    rw [Nat.sub_zero,show j=(j-1)+1 from by omega] 
    have H (m : ℕ) (L : ℕ) : layerPhase (m+1) (rowCoins c m) (c (m+1)) L=0 := by
      induction m generalizing L with
      | zero => rfl
      | succ m ih => rw [rowCoins,layerPhase]; exact ih _
    generalize j-1=m
    cases m with
    | zero => simp [actualPhase,layerPhase,passedAmount,frac,h₀]
    | succ m => simp [actualPhase,H,passedAmount,h₀,Nat.mod_one]
  unfold actualPhase
  rw [phase_after_pass c j (j-i-1) (by omega),show j-(j-i-1)-1=i by omega]
  unfold frac
  conv_rhs => rw [show j-i=(j-i-1)+1 by omega,passedAmount,show j-(j-i-1)-1=i by omega]

theorem passed_amount_step (c : ℕ → ℕ) (j i : ℕ) (hi : i < j) :
    prescribedDigits c j (j-i)*c i =
      (passedAmount c j (j-(i+1)):ℝ)-passedAmount c j (j-i) := by
  unfold prescribedDigits
  rw [show j-(j-i)=i by omega,show j-i-1=j-(i+1) by omega]
  conv_rhs => rhs; rw [show j-i=j-(i+1)+1 by omega,passedAmount,show j-(j-(i+1))-1=i by omega]
  have h := Nat.div_add_mod (passedAmount c j (j-(i+1))) (c i)
  rw [eq_sub_iff_add_eq,mul_comm]
  exact_mod_cast h

def truncatedRemainder (c : ℕ → ℕ) (d j i : ℕ) : ℝ :=
  if j-i < d then passedAmount c j (j-i) else 0

private theorem telescoping_digit (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) (j i : ℕ) (hi : i < j) :
    depthCoefficient d (scaledDigitCoefficient d ε (prescribedDigits c)) ε (actualActive c d) j i *
      ((c i:ℝ)*ε^i) = (truncatedRemainder c d j (i+1)-truncatedRemainder c d j i)*ε^j := by
  have pow : ε^(j-i)*ε^i=ε^j := by rw [← pow_add,Nat.sub_add_cancel hi.le]
  have hp := passed_amount_step c j i hi
  have he : prescribedDigits c j (j-i)*ε^(j-i)*((c i:ℝ)*ε^i) =
      ((passedAmount c j (j-(i+1)):ℝ)-passedAmount c j (j-i))*ε^j := by
    rw [← hp,← pow]
    ring
  unfold depthCoefficient scaledDigitCoefficient truncatedRemainder
  rcases lt_trichotomy (j-i) d with h|h|h
  · rw [if_pos h.le,if_neg (by omega),if_pos (by omega),if_pos h,add_zero]
    exact he
  · rw [if_pos h.le,if_pos (show j-(i+1)<d by omega),if_neg (show ¬ j-i<d by omega),sub_zero,add_mul,he]
    by_cases hz : i=0
    · subst i
      have hj : j=d := by omega
      have hr : passedAmount c j (j-0)=0 := by
        rw [show j-0=(j-1)+1 by omega,passedAmount,show j-(j-1)-1=0 by omega,h₀,Nat.mod_one]
      rw [if_neg (by omega),hr]
      simp
    · have hx : actualActive c d j=(passedAmount c j (j-i):ℝ)/c i := by
        unfold actualActive
        rw [show j-d=i by omega,actual_phase_remainder c h₀ j i hi]
      rw [if_pos (by omega),hx,← h]
      have hci := (hc i).ne'
      rw [← pow]
      field_simp
      ring
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    ring

theorem actual_normalized_prefix (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) (j : ℕ) :
    normalizedCoinPrefix d (scaledDigitCoefficient d ε (prescribedDigits c)) ε
      (actualActive c d) j = (c j:ℝ)*ε^j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    unfold normalizedCoinPrefix
    rw [triangularSolve]
    by_cases hj : j=0
    · subst j
      rw [Fintype.sum_empty,add_zero,h₀,Nat.cast_one,pow_zero,one_mul]
      rfl
    have H₀ : truncatedRemainder c d j 0=0 := by
      have H : passedAmount c j j=0 := by
        conv_lhs => rhs; rw [show j=(j-1)+1 by omega]
        rw [passedAmount,show j-(j-1)-1=0 by omega,h₀,Nat.mod_one]
      simp [truncatedRemainder,H]
    have Hj : truncatedRemainder c d j j=(c j:ℝ) := by
      simp [truncatedRemainder,passedAmount,show 0<d by omega]
    change (if j=0 then (1:ℝ) else 0)+
      (∑ i : Fin j, depthCoefficient d (scaledDigitCoefficient d ε (prescribedDigits c)) ε
        (actualActive c d) j i * normalizedCoinPrefix d
          (scaledDigitCoefficient d ε (prescribedDigits c)) ε (actualActive c d) i) = _
    rw [if_neg hj,zero_add]
    calc
      _ = ∑ i : Fin j, (truncatedRemainder c d j (i.val+1)-truncatedRemainder c d j i)*ε^j := by
        apply sum_congr rfl
        intro i _
        rw [ih i i.isLt,telescoping_digit c h₀ hc hd ε j i i.isLt]
      _ = _ := by
        rw [← sum_mul,Fin.sum_univ_eq_sum_range
          (fun i => truncatedRemainder c d j (i+1)-truncatedRemainder c d j i),
          sum_range_sub,H₀,Hj,sub_zero]

def actualCoefficients (c : ℕ → ℕ) (d : ℕ) (ε : ℝ) :=
  scaledDigitCoefficient d ε (prescribedDigits c)

theorem actual_prefix_weight (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (he : ε ≠ 0) {i j : ℕ} (hi : i ≤ j) :
    prefixWeight d (actualCoefficients c d ε) ε (actualActive c d) i j =
      actualBeta c ε j i := by
  unfold prefixWeight actualCoefficients actualBeta
  rw [actual_normalized_prefix c h₀ hc hd,actual_normalized_prefix c h₀ hc hd]
  have H := (hc j).ne'
  have e : ε^(j-i)*ε^i=ε^j := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [← e]
  field_simp

theorem actual_normalized_ratio (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (he : ε ≠ 0) {i : ℕ} (hi : 0 < i) :
    normalizedCoinRatio d (actualCoefficients c d ε) ε (actualActive c d) i =
      actualRatio c i*ε := by
  unfold normalizedCoinRatio actualCoefficients actualRatio
  rw [actual_normalized_prefix c h₀ hc hd,actual_normalized_prefix c h₀ hc hd]
  have H := (hc (i-1)).ne'
  rw [show ε^i=ε^(i-1)*ε by rw [← pow_succ,Nat.sub_add_cancel hi]]
  field_simp

theorem actual_quadratic_weight (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (he : ε ≠ 0) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    quadraticWeight d (actualCoefficients c d ε) ε (actualActive c d) i j =
      actualAlpha c ε j i := by
  unfold quadraticWeight actualAlpha
  rw [actual_prefix_weight c h₀ hc hd he hij]
  have H : prefixWeight d (actualCoefficients c d ε) ε (actualActive c d) i (i-1) =
      actualRatio c i*ε := actual_normalized_ratio c h₀ hc hd he hi
  rw [H]; ring

/-- Fixed denominators and digits at earlier levels recover the actual
greedy fractions when evaluated at the actual active coordinate. -/
theorem actual_fraction_step (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    (j i : ℕ) (hi : i+1 < j) :
    actualPhase c j (i+1) =
      (prescribedDigits c j (j-i) + actualPhase c j i)/actualRatio c (i+1) := by
  rw [actual_phase_remainder c h₀ j i (by omega),actual_phase_remainder c h₀ j (i+1) hi,
    actualRatio,Nat.add_sub_cancel]
  have ha := (hc i).ne'
  have hb := (hc (i+1)).ne'
  field_simp
  linarith only [passed_amount_step c j i (by omega)]

def descendingDigits (c : ℕ → ℕ) (d j : ℕ) (ε : ℝ) (r : ℕ) :=
  prescribedDigits c j (d-r)*ε

theorem actual_active_fraction (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d j r : ℕ} (hj : d < j) (hr : r < d) {ε : ℝ} (he : ε ≠ 0) :
    activeFraction d j (actualCoefficients c d ε) ε (descendingDigits c d j ε)
      (actualActive c d) r = actualPhase c j (j-d+r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let i := j-d+r
    have H := actual_normalized_ratio c h₀ hc (show 1 ≤ d by omega) he
      (show 0 < i+1 by omega)
    rw [show j-d+(r+1)=i+1 by unfold i; omega,
      actual_fraction_step c h₀ hc j i (by unfold i; omega)]
    unfold activeFraction at *
    rw [earlierFraction,ih (by omega),columnRatios]
    change (prescribedDigits c j (d-r)*ε+ε*actualPhase c j i)/
      normalizedCoinRatio d (actualCoefficients c d ε) ε (actualActive c d) (i+1) = _
    rw [H,show d-r=j-i by unfold i; omega, mul_comm ε,← add_mul]
    exact mul_div_mul_right _ _ he

def interpolatedPhase (c : ℕ → ℕ) (d : ℕ) (ε : ℝ) (x : ℕ → ℝ) (j i : ℕ) :=
  if d < j ∧ i < j ∧ j-i ≤ d then
    activeFraction d j (actualCoefficients c d ε) ε (descendingDigits c d j ε) x (d-(j-i))
  else actualPhase c j i

theorem interpolated_phase_actual (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    (d : ℕ) {ε : ℝ} (he : ε ≠ 0) :
    interpolatedPhase c d ε (actualActive c d) = actualPhase c := by
  funext j i
  unfold interpolatedPhase
  split
  · rename_i h
    rw [actual_active_fraction c h₀ hc h.1 (by omega) he,show j-d+(d-(j-i))=i by omega]
  · rfl

def coinInterpolantB (c : ℕ → ℕ) (d k : ℕ) (ε : ℝ) (x : ℕ → ℝ) :=
  let a := actualCoefficients c d ε
  smoothCost d k ε (actualTop c) (fun j i => quadraticWeight d a ε x i j)
    (fun j i => prefixWeight d a ε x i j) (interpolatedPhase c d ε x)

theorem smooth_correction_congr (d : ℕ) (ε : ℝ) (A B A' B' h : ℕ → ℕ → ℝ)
    (H : ∀ j i, i < j → 0 < i → j-i ≤ d → A j i=A' j i ∧ B j i=B' j i) (j : ℕ) :
    smoothCorrection d ε A B h j=smoothCorrection d ε A' B' h j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    unfold smoothCorrection at *
    rw [triangularSolve.eq_1 (retainedMatrix d ε B h) _ j,
        triangularSolve.eq_1 (retainedMatrix d ε B' h) _ j]
    congr 1
    · apply sum_congr rfl
      intro i _
      unfold retainedEntry
      split
      · rename_i hi
        simp only [(H j i i.isLt hi.1 hi.2).1]
      · rfl
    · apply sum_congr rfl
      intro i _
      rw [ih i i.isLt]
      unfold retainedMatrix retainedEntry
      split
      · rename_i hi
        simp only [(H j i i.isLt hi.1 hi.2).2]
      · rfl

theorem coin_interpolant_actual (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {T : ℝ} (ht : 0 < T) :
    coinInterpolantB c d (k+1) T⁻¹ (actualActive c d) =
      T^(d-1)*rowApproxMean d (rowCoins c k) (c (k+1)) := by
  rw [← actual_smooth_cost c h₀ hc d k ht]
  unfold coinInterpolantB
  rw [interpolated_phase_actual c h₀ hc d (inv_ne_zero ht.ne')]
  dsimp only [smoothCost]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  apply smooth_correction_congr
  intro k i hi hi' _
  exact ⟨actual_quadratic_weight c h₀ hc hd (inv_ne_zero ht.ne') hi' hi.le,
    actual_prefix_weight c h₀ hc hd (inv_ne_zero ht.ne') hi.le⟩

end Coins
