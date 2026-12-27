import CoinProof.DepthGradient
import CoinProof.DepthComparison

noncomputable section
namespace Coins
open Finset

def layerMass (r : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => layerPhase r cs a n + layerMass r cs a

def layerSquares (r : ℕ) (φ : ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => (if r ≤ cs.length then (layerPhase r cs a n-φ)^2/2 else 0)+
      layerSquares r φ cs a

theorem absent_layer (r : ℕ) (cs : List ℕ) (a n : ℕ) (hr : cs.length < r) :
    layerPhase r cs a n=0 := by
  induction r generalizing cs a n with
  | zero => omega
  | succ r ih =>
    cases cs with
    | nil => rfl
    | cons c cs => exact ih cs c (n%a) (by simp at hr; omega)

theorem layer_squares_nonnegative (r : ℕ) (φ : ℝ) (cs : List ℕ) (n : ℕ) :
    0 ≤ layerSquares r φ cs n := by
  induction cs generalizing n with
  | nil => exact le_rfl
  | cons a cs ih =>
    rw [layerSquares]
    exact add_nonneg (by split <;> positivity) (ih a)

theorem layer_completion (r : ℕ) (φ : ℝ) (cs : List ℕ) (n : ℕ) :
    phaseHalfSum r cs n = ((cs.length-r:ℕ):ℝ)*φ^2/2-
      (φ-1/2)*layerMass r cs n-layerSquares r φ cs n := by
  induction cs generalizing n with
  | nil => simp [phaseHalfSum,layerMass,layerSquares]
  | cons a cs ih =>
    rw [phaseHalfSum,phaseHalf,layerMass,layerSquares,List.length_cons,ih]
    by_cases h : r ≤ cs.length
    · rw [if_pos h,show cs.length+1-r=cs.length-r+1 by omega,Nat.cast_add,Nat.cast_one]
      unfold P
      ring
    · rw [if_neg h,absent_layer r cs a n (by omega),show cs.length+1-r=cs.length-r by omega]
      unfold P
      ring

theorem layer_score_ceiling (r : ℕ) (cs : List ℕ) (n : ℕ) :
    phaseHalfSum r cs n ≤ ((cs.length-r:ℕ):ℝ)/8 := by
  rw [layer_completion r (1/2)]
  linarith only [layer_squares_nonnegative r (1/2) cs n]

def adjustedRowCost (d : ℕ) (T φ : ℝ) (cs : List ℕ) (n : ℕ) :=
  T^(d-1)*rowApproxMean d cs n + (φ-1/2)*layerMass d cs n/T

def exchangeCap (d : ℕ) (D : ℝ) (k : ℕ) := layersCap d k+expansionCap d D k

theorem scaled_layer_cost (d : ℕ) (hd : 1 ≤ d) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hD : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) (φ : ℝ) :
    |T^(d+1)*mean cs n-(T^2*adjustedRowCost d T φ cs n-
      T*((cs.length-d:ℕ):ℝ)*φ^2/2+T*layerSquares d φ cs n+
      sumK d T cs n-phaseHalfSum (d+1) cs n)| ≤ exchangeCap d D cs.length/T := by
  have hp : 0 < T := by linarith
  have h := mul_le_mul_of_nonneg_left (greedy_two_layer_expansion d hd ht hD v b)
    (sq_nonneg T)
  rw [← abs_of_nonneg (sq_nonneg T),← abs_mul,abs_of_nonneg (sq_nonneg T),
    layer_completion d φ] at h
  convert h using 1
  · congr 1
    unfold adjustedRowCost
    rw [show T^(d+1)=T^(d-1)*T^2 by rw [← pow_add]; congr 1; omega]
    field_simp
    ring
  · unfold exchangeCap
    field_simp

/-- Comparison of actual systems, keeping the realized competitor's
squared error. The optimizer's square is discarded by nonnegativity. -/
theorem actual_exchange_bound (d : ℕ) (hd : 1 ≤ d) {cs ds : List ℕ} {N : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hD : 0 ≤ D) (v : Valid cs N) (b : All (Band T D) cs N)
    (v' : Valid ds N) (b' : All (Band T D) ds N) (hlen : ds.length=cs.length) (φ : ℝ) :
    T^(d+1)*(mean ds N-mean cs N) ≤
      T^2*(adjustedRowCost d T φ ds N-adjustedRowCost d T φ cs N)+
      T*layerSquares d φ ds N+(sumK d T ds N-sumK d T cs N)+
      (((cs.length-(d+1):ℕ):ℝ)/8-phaseHalfSum (d+1) ds N)+
      2*exchangeCap d D cs.length/T := by
  have H := (abs_le.mp (scaled_layer_cost d hd ht hD v b φ)).1
  have H' := (abs_le.mp (scaled_layer_cost d hd ht hD v' b' φ)).2
  rw [hlen] at H'
  have sq := mul_nonneg (by linarith : 0 ≤ T) (layer_squares_nonnegative d φ cs N)
  rw [mul_div_assoc 2]
  linarith only [H,H',sq,layer_score_ceiling (d+1) cs N]

theorem layer_exchange_rounding {cs : List ℕ} {N k n d : ℕ} (opt : Optimal N k cs)
    (hd : 1 ≤ d) {T D s φ δ : ℝ} (ht : 1 ≤ T) (hD : 0 ≤ D)
    (b : All (Band T D) cs N) (hs : 1 ≤ s) (size : (n:ℝ)=s+2)
    (count : ((cs.length-(d+1):ℕ):ℝ)=s)
    (a : Fin n → ℤ) (z : Fin n → ℝ)
    (sum : ∑ i,(a i:ℝ)=∑ i,z i)
    (small : 8*s*(s+1)*δ < 7*s-1)
    (witness : ∀ i j, i ≠ j → ∃ ds, Valid ds N ∧ ds.length+1=k ∧ All (Band T D) ds N ∧
      ∃ e₁ e₂ e₃ e₄ : ℝ,
      T^2*(adjustedRowCost d T φ ds N-adjustedRowCost d T φ cs N) ≤
        halfEnergy (fun h => (unitTransfer a i j h:ℝ)-z h) -
          halfEnergy (fun h => (a h:ℝ)-z h) + e₁ ∧
      T*layerSquares d φ ds N ≤ e₂ ∧
      |sumK d T ds N-sumK d T cs N| ≤ e₃ ∧
      s/8-1/(8*s)-e₄ ≤ phaseHalfSum (d+1) ds N ∧
      e₁+e₂+e₃+e₄+2*exchangeCap d D cs.length/T ≤ δ) :
    ∀ i, a i=⌊z i⌋ ∨ a i=⌈z i⌉ := by
  have hp : 0 < T := by linarith
  apply greedy_row_rounding opt (pow_pos hp (d+1)) hs size a z sum small
  intro i j hij
  obtain ⟨ds,v,hl,hb,e₁,e₂,e₃,e₄,h₁,h₂,h₃,h₄,he⟩ := witness i j hij
  refine ⟨ds,v,hl,?_⟩
  have H := actual_exchange_bound d hd ht hD opt.1 b v hb (by have := opt.2.1; omega) φ
  rw [count] at H
  linarith only [H,h₁,h₂,(abs_le.mp h₃).2,h₄,he]

theorem indexed_layer_mass (c : ℕ → ℕ) (h₀ : c 0=1) (d k : ℕ) :
    layerMass d (rowCoins c k) (c (k+1)) =
      ∑ j ∈ Ico (d+1) (k+2), actualPhase c j (j-d-1) := by
  induction k with
  | zero =>
    cases d with
    | zero => simp [layerMass,rowCoins,actualPhase,layerPhase,h₀,frac,Nat.mod_one]
    | succ d =>
      rw [Ico_eq_empty_of_le (by omega : 2 ≤ d+1+1)]
      simp [rowCoins,layerMass]
  | succ k ih =>
    rw [rowCoins,layerMass,ih]
    by_cases h : d+1 ≤ k+2
    · rw [sum_Ico_succ_top h,add_comm]
      congr 1
      unfold actualPhase
      rw [show k+1+1-(k+1+1-d-1)-1=d by omega]
      rfl
    · rw [absent_layer d (rowCoins c k) _ _ (by rw [row_coins_length]; omega),
        Ico_eq_empty_of_le (by omega : k+2 ≤ d+1),
        Ico_eq_empty_of_le (by omega : k+1+2 ≤ d+1)]
      simp

theorem actual_phase_mass_identity (c : ℕ → ℕ) (h₀ : c 0=1)
    (hc : ∀ i, 0 < (c i:ℝ)) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {ε : ℝ} (he : ε ≠ 0) :
    normalizedPhaseMass d (k+1) (actualCoefficients c d ε) ε (actualActive c d) =
      ε*((∑ j ∈ Ico (d+1) (k+2), prescribedDigits c j (d+1))+
        layerMass d (rowCoins c k) (c (k+1))) := by
  rw [indexed_layer_mass c h₀,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  have H := (mem_Ico.mp hj).1
  have hi : 0 < j-d := by omega
  have hr : actualRatio c (j-d) ≠ 0 := div_ne_zero (hc _).ne' (hc _).ne'
  have step := actual_fraction_step c h₀ hc j (j-d-1) (by omega)
  rw [Nat.sub_add_cancel hi,show j-(j-d-1)=d+1 by omega] at step
  rw [actual_normalized_ratio c h₀ hc hd he hi,actualActive,step]
  field_simp

def tiltedCost (c : ℕ → ℕ) (d k : ℕ) (ε φ : ℝ) (x : ℕ → ℝ) :=
  coinInterpolantB c d k ε x + (φ-1/2)*normalizedPhaseMass d k (actualCoefficients c d ε) ε x

theorem actual_tilted_cost (c : ℕ → ℕ) (h₀ : c 0=1)
    (hc : ∀ i, 0 < (c i:ℝ)) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {T : ℝ} (ht : 0 < T) (φ : ℝ) :
    tiltedCost c d (k+1) T⁻¹ φ (actualActive c d) =
      adjustedRowCost d T φ (rowCoins c k) (c (k+1))+
      (φ-1/2)*(∑ j ∈ Ico (d+1) (k+2),prescribedDigits c j (d+1))/T := by
  rw [tiltedCost,coin_interpolant_actual c h₀ hc hd k ht,
    actual_phase_mass_identity c h₀ hc hd k (inv_ne_zero ht.ne'),adjustedRowCost]
  ring

end Coins
