import CoinProof.DepthLayers

noncomputable section
namespace Coins

def layerPhase : ℕ → List ℕ → ℕ → ℕ → ℝ
  | 0, _, a, L => frac a L
  | _+1, [], _, _ => 0
  | r+1, b::cs, a, L => layerPhase r cs b (L%a)

theorem layer_phase_range (r : ℕ) {cs : List ℕ} {a : ℕ} (v : Valid cs a) (L : ℕ) :
    0 ≤ layerPhase r cs a L ∧ layerPhase r cs a L < 1 := by
  induction r generalizing cs a L with
  | zero => exact frac_mem (vp v) L
  | succ r ih =>
    cases cs with
    | nil => simp [layerPhase]
    | cons b cs => exact ih (valid_up v.2.2 (Nat.sub_le b 1)) (L%a)

private theorem phase_half_le {x : ℝ} (h : 0 ≤ x ∧ x < 1) : |P x/2| ≤ 1 := by
  unfold P
  rw [abs_le]
  constructor <;> nlinarith [h.1,h.2]

def lowerCostCap (d k : ℕ) : ℝ := 2*(1+2*((k:ℝ)+1))+rowCap d (k+1)

theorem lower_cost_bound (d : ℕ) {cs : List ℕ} {a c : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid (c::cs) a) (b : All (Band T D) (c::cs) a) :
    |(rowCorrections d (c::cs) a).headD 0| ≤ lowerCostCap d cs.length := by
  have hv := valid_up v.2.2 (Nat.sub_le c 1)
  have hc := vp hv
  have ha := vp v
  have h := depth_column_bound 0 ht hv b.2 (K := 1+2*((cs.length:ℝ)+1)) le_rfl a
  simp only [depthColumn,sub_zero,pow_zero,mul_one,one_mul] at h
  have h₁ : |correction cs c a| ≤ 2*(1+2*((cs.length:ℝ)+1)) := by
    rw [← column_correction hv,abs_div,abs_of_pos ha,div_le_iff₀ ha]
    have hr := (le_div_iff₀ hc).mp b.1.1
    linarith only [h,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 1+2*((cs.length:ℝ)+1) by positivity)]
  let E := (rowCorrections d (c::cs) a).headD 0
  have he : |correction cs c a-E| * T^d ≤ rowCap d (cs.length+1) :=
    (row_corrections_bound d ht v b).1
  have h₂ := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ ht : 1 ≤ T^d)).trans he
  unfold lowerCostCap
  linarith only [h₁,h₂,abs_sub_abs_le_abs_sub E (correction cs c a),abs_sub_comm E (correction cs c a)]

private theorem scaled_coin_gap {a n T D : ℝ} (ha : 0 < a) (b : Band T D (n/a)) :
    |n-T*a| ≤ D*a := by
  have h := mul_le_mul_of_nonneg_right b.2.2 ha.le
  rwa [← abs_of_pos ha,← abs_mul,abs_of_pos ha,sub_mul,div_mul_cancel₀ _ ha.ne'] at h

def digitCap (d : ℕ) (D : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 2*(2*D+1)
  | 0, k+1 => 2*(2*D+1+lowerCostCap d k)
  | _+1, 0 => 0
  | r+1, k+1 => 2*(digitCap d D r k+D)

private theorem scale_step {x T a n K : ℝ} (hx : |x| ≤ K*a)
    (ht : 0 ≤ T) (hk : 0 ≤ K) (hr : T/2*a ≤ n) : |x| * T ≤ 2*K*n := by
  linarith only [mul_le_mul_of_nonneg_right hx ht,mul_le_mul_of_nonneg_left hr hk]

private theorem first_digit_bound {a n T D ρ x E M : ℝ} (ha : 0 < a)
    (b : Band T D (n/a)) (hρ : |ρ-T| ≤ D) (hx : 0 ≤ x ∧ x < 1) (he : |E| ≤ M) :
    |-a*((ρ-1)*P x/2+x*E)+n*(P x/2)| ≤ (2*D+1+M)*a := by
  have h₁ := scaled_coin_gap ha b
  have h₂ := mul_le_mul_of_nonneg_right hρ ha.le
  rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha,sub_mul] at h₂
  have h₃ : |n-a*(ρ-1)| ≤ (2*D+1)*a := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2,ha]
  rw [show -a*((ρ-1)*P x/2+x*E)+n*(P x/2)=(n-a*(ρ-1))*(P x/2)-a*(x*E) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos ha,abs_of_nonneg hx.1]
  have h₄ := mul_le_of_le_one_left (abs_nonneg E) hx.2.le
  linarith only [(mul_le_of_le_one_right (abs_nonneg _) (phase_half_le hx)).trans h₃,
    mul_le_mul_of_nonneg_left (h₄.trans he) ha.le]

theorem digit_cap_nonneg (d : ℕ) {D : ℝ} (hd : 0 ≤ D) (r k : ℕ) :
    0 ≤ digitCap d D r k := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => rw [digitCap]; positivity
    | succ k => rw [digitCap,lowerCostCap]; have := rowCap_nonneg d (k+1); positivity
  | succ r ih =>
    cases k with
    | zero => exact le_rfl
    | succ k => rw [digitCap]; have := ih k; positivity

/-- Uniform replacement of an extra digit by its unweighted phase quadratic.
The outer endpoint n stays fixed while the column argument L takes remainders. -/
theorem digit_leading_bound (d r : ℕ) {cs : List ℕ} {a n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hd : 0 ≤ D) (v : Valid (a::cs) n)
    (b : All (Band T D) (a::cs) n) (L : ℕ) :
    |layerTerm r cs a L (rowCorrections d cs a)*T^r+(n:ℝ)*(P (layerPhase r cs a L)/2)| * T ≤
      digitCap d D r cs.length*n := by
  induction r generalizing cs a n L with
  | zero =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    have hr := (le_div_iff₀ ha).mp b.1.1
    cases cs with
    | nil =>
      have h := first_digit_bound ha b.1 b.2.2.2 (frac_mem ha L)
        (show |(0:ℝ)| ≤ 0 by simp)
      simp only [layerTerm,layerPhase,pow_zero,mul_one]
      apply scale_step _ (by linarith) (by positivity) hr
      simpa only [mul_zero,add_zero,mul_div_assoc,mul_assoc] using h
    | cons c cs =>
      have h := first_digit_bound ha b.1 b.2.1.2.2 (frac_mem ha L) (lower_cost_bound d ht hv b.2)
      simp only [layerTerm,layerPhase,pow_zero,mul_one,List.length_cons,digitCap]
      exact scale_step h (by linarith)
        (by have := (abs_nonneg _).trans (lower_cost_bound d ht hv b.2); positivity) hr
  | succ r ih =>
    cases cs with
    | nil => simp [layerTerm,layerPhase,digitCap,P]
    | cons c cs =>
      have hv := valid_up v.2.2 (Nat.sub_le a 1)
      have ha := vp hv
      have hr := (le_div_iff₀ ha).mp b.1.1
      have h := ih hv b.2 (L%a)
      let y := P (layerPhase r cs c (L%a))/2
      let x := layerTerm r cs c (L%a) (rowCorrections d cs c)
      have hy : |y| ≤ 1 := phase_half_le
        (layer_phase_range r (valid_up hv.2.2 (Nat.sub_le c 1)) (L%a))
      change |x*T^r+(a:ℝ)*y| * T ≤ _ at h
      change |x*T^(r+1)+(n:ℝ)*y| * T ≤ digitCap d D (r+1) (cs.length+1)*n
      rw [digitCap,show x*T^(r+1)+(n:ℝ)*y=(x*T^r+(a:ℝ)*y)*T+(n-T*a)*y by rw [pow_succ]; ring]
      have hp := digit_cap_nonneg d hd r cs.length
      apply scale_step _ (by linarith) (by positivity) hr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (by linarith : 0 < T),abs_mul,add_mul]
      exact add_le_add h ((mul_le_of_le_one_right (abs_nonneg _) hy).trans (scaled_coin_gap ha b.1))

def phaseHalf (r : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => P (layerPhase r cs a n)/2

def phaseHalfSum (r : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => phaseHalf r (a::cs) n + phaseHalfSum r cs a

def phaseCapAt (d r : ℕ) (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => digitCap d D r k

theorem first_layer_leading (d : ℕ) {cs : List ℕ} {a : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hd : 0 ≤ D) (v : Valid cs a) (b : All (Band T D) cs a) :
    |firstLayer d cs a*T^d+phaseHalf d cs a| * T ≤ phaseCapAt d d D cs.length := by
  cases cs with
  | nil => simp [firstLayer,phaseHalf,phaseCapAt]
  | cons c cs =>
    have ha := vp v
    rw [firstLayer,phaseHalf,div_mul_eq_mul_div,div_add' _ _ _ ha.ne',abs_div,abs_of_pos ha,
      div_mul_eq_mul_div,div_le_iff₀ ha,List.length_cons,phaseCapAt]
    simpa only [mul_comm] using digit_leading_bound d d ht hd v b a

/-- K in actual column coordinates. The first summand is the centered
extra digit, the second is the leading propagation from the preceding column. -/
def columnK (d : ℕ) (T : ℝ) (cs : List ℕ) (a n : ℕ) :=
  T*(firstLayer d (a::cs) n*T^d+phaseHalf d (a::cs) n)+
    (T*a/n)*frac a n*phaseHalf d cs a

def sumK (d : ℕ) (T : ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => columnK d T cs a n + sumK d T cs a

private theorem leading_weight {a n T D : ℝ} (ha : 0 < a) (hn : 0 < n) (ht : 1 ≤ T)
    (b : Band T D (n/a)) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    |T*a/n*x| ≤ 2 := by
  have hp : 0 < T := by linarith
  rw [abs_of_nonneg (mul_nonneg (by positivity) hx.1)]
  exact (mul_le_of_le_one_right (by positivity) hx.2.le).trans
    ((div_le_iff₀ hn).mpr (by linarith only [(le_div_iff₀ ha).mp b.1]))

theorem column_K_bound (d : ℕ) {cs : List ℕ} {a n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hd : 0 ≤ D) (v : Valid (a::cs) n) (b : All (Band T D) (a::cs) n) :
    |columnK d T cs a n| ≤ digitCap d D d cs.length+2 := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  have ha := vp hv
  have h := first_layer_leading d ht hd v b
  have hh : |phaseHalf d cs a| ≤ 1 := by
    cases cs with
    | nil => simp [phaseHalf]
    | cons c cs => exact phase_half_le (layer_phase_range d (valid_up hv.2.2 (Nat.sub_le c 1)) a)
  unfold columnK
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm,abs_mul,abs_of_pos (by linarith : 0 < T)]
    exact h
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (leading_weight ha (vp v) ht b.1 (frac_mem ha n))

def expansionCap (d : ℕ) (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => digitCap d D (d+1) k + 2*phaseCapAt d d D k + expansionCap d D k

theorem layer_pair_centered (d : ℕ) {cs : List ℕ} {a n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hd : 0 ≤ D) (v : Valid (a::cs) n) (b : All (Band T D) (a::cs) n) :
    |layerPair d cs a n*T^(d+1)+T*phaseHalf d (a::cs) n-columnK d T cs a n+
      phaseHalf (d+1) (a::cs) n| * T ≤ digitCap d D (d+1) cs.length+2*phaseCapAt d d D cs.length := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  have hn := vp v
  have ha := vp hv
  have hp : 0 < T := by linarith
  let e := layerTerm (d+1) cs a n (rowCorrections d cs a)
  let y := phaseHalf (d+1) (a::cs) n
  have h := digit_leading_bound d (d+1) ht hd v b n
  have h₁ : |(e*T^(d+1)+n*y)/n| * T ≤ digitCap d D (d+1) cs.length := by
    rw [abs_div,abs_of_pos hn,div_mul_eq_mul_div,div_le_iff₀ hn]
    exact h
  have h₂ := first_layer_leading d ht hd hv b.2
  have h₃ := leading_weight ha hn ht b.1 (frac_mem ha n)
  rw [show layerPair d cs a n*T^(d+1)+T*phaseHalf d (a::cs) n-columnK d T cs a n+y =
      (e*T^(d+1)+n*y)/n-(T*a/n*frac a n)*(firstLayer d cs a*T^d+phaseHalf d cs a) by
        unfold layerPair columnK e
        rw [firstLayer,pow_succ]
        field_simp
        ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans ?_
  rw [add_mul,abs_mul (T*a/n*frac a n),mul_assoc]
  exact add_le_add h₁ (mul_le_mul h₃ h₂ (by positivity) (by norm_num))

theorem layers_centered (d : ℕ) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) :
    |layerTotal d cs n*T^(d+1)+T*phaseHalfSum d cs n-sumK d T cs n+
      phaseHalfSum (d+1) cs n| * T ≤ expansionCap d D cs.length := by
  induction cs generalizing n with
  | nil => simp [layerTotal,phaseHalfSum,sumK,expansionCap]
  | cons a cs ih =>
    have h₁ := layer_pair_centered d ht hd v b
    have h₂ := ih (valid_up v.2.2 (Nat.sub_le a 1)) b.2
    rw [layerTotal,phaseHalfSum,sumK,phaseHalfSum,List.length_cons,expansionCap]
    rw [show (layerPair d cs a n+layerTotal d cs a)*T^(d+1)+
        T*(phaseHalf d (a::cs) n+phaseHalfSum d cs a)-
        (columnK d T cs a n+sumK d T cs a)+
        (phaseHalf (d+1) (a::cs) n+phaseHalfSum (d+1) cs a) =
        (layerPair d cs a n*T^(d+1)+T*phaseHalf d (a::cs) n-columnK d T cs a n+
          phaseHalf (d+1) (a::cs) n)+
        (layerTotal d cs a*T^(d+1)+T*phaseHalfSum d cs a-sumK d T cs a+
          phaseHalfSum (d+1) cs a) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by linarith : 0 ≤ T)).trans ?_
    rw [add_mul]
    exact add_le_add h₁ h₂

def totalKCap (d : ℕ) (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => digitCap d D d k+2+totalKCap d D k

theorem sum_K_bound (d : ℕ) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) :
    |sumK d T cs n| ≤ totalKCap d D cs.length := by
  induction cs generalizing n with
  | nil => simp [sumK,totalKCap]
  | cons a cs ih =>
    rw [sumK,List.length_cons,totalKCap]
    exact (abs_add_le _ _).trans (add_le_add (column_K_bound d ht hd v b)
      (ih (valid_up v.2.2 (Nat.sub_le a 1)) b.2))

/-- The two following layers in the manuscript expansion. The error
constant depends only on the digit depth, band width and dimension. -/
theorem greedy_two_layer_expansion (d : ℕ) (hd : 1 ≤ d) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (hD : 0 ≤ D) (v : Valid cs n) (b : All (Band T D) cs n) :
    |T^(d-1)*mean cs n-(T^(d-1)*rowApproxMean d cs n-phaseHalfSum d cs n/T+
      (sumK d T cs n-phaseHalfSum (d+1) cs n)/T^2)| ≤
        (layersCap d cs.length+expansionCap d D cs.length)/T^3 := by
  have hp : 0 < T := by linarith
  have h₁ := frozen_layer_expansion d hd ht v b
  have h₂ := layers_centered d ht hD v b
  let R := layerTotal d cs n*T^(d+1)+T*phaseHalfSum d cs n-sumK d T cs n+
      phaseHalfSum (d+1) cs n
  have h₃ : |R/T^2| ≤ expansionCap d D cs.length/T^3 := by
    rw [abs_div,abs_of_pos (pow_pos hp _),div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
    rw [show T^3=T*T^2 by ring,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have he : T^(d-1)*mean cs n-(T^(d-1)*rowApproxMean d cs n-phaseHalfSum d cs n/T+
      (sumK d T cs n-phaseHalfSum (d+1) cs n)/T^2) =
      (T^(d-1)*mean cs n-T^(d-1)*rowApproxMean d cs n-T^(d-1)*layerTotal d cs n)+R/T^2 := by
    unfold R
    rw [show T^(d+1)=T^(d-1)*T^2 by rw [← pow_add]; congr 1; omega]
    field_simp
    ring
  rw [he,add_div (layersCap d cs.length)]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₃)

end Coins
