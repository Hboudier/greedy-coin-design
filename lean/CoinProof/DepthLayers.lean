import CoinProof.DepthCost

noncomputable section
namespace Coins

/-- A single extra digit, evaluated with the lower corrections held fixed.
Index zero refers to the first digit in the current column. -/
def layerTerm : ℕ → List ℕ → ℕ → ℕ → List ℝ → ℝ
  | 0, [], a, L, _ => -(a:ℝ)*((a:ℝ)-1)*P (frac a L)/2
  | 0, b::_, a, L, es =>
    -(a:ℝ)*(((a:ℝ)/b-1)*P (frac a L)/2+frac a L*es.headD 0)
  | _+1, [], _, _, _ => 0
  | r+1, b::cs, a, L, es => layerTerm r cs b (L%a) es.tail

theorem approx_column_next (r : ℕ) (cs : List ℕ) (a L : ℕ) (es : List ℝ) :
    approxColumn (r+1) cs a L es = approxColumn r cs a L es + layerTerm r cs a L es := by
  induction r generalizing cs a L es with
  | zero => cases cs <;> simp [approxColumn,layerTerm,column]
  | succ r ih =>
    cases cs <;> simp [approxColumn,layerTerm,ih,add_assoc]

/-- First omitted digit of the column whose endpoint is n. -/
def firstLayer (d : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => layerTerm d cs a n (rowCorrections d cs a)/n

/-- Both direct terms and the propagation through exactly one leading digit. -/
def layerPair (d : ℕ) (cs : List ℕ) (a n : ℕ) : ℝ :=
  let es := rowCorrections d cs a
  (layerTerm d cs a n es + layerTerm (d+1) cs a n es -
    (a:ℝ)*frac a n*firstLayer d cs a)/n

def layerTotal (d : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => layerPair d cs a n + layerTotal d cs a

def firstLayerCap (d k : ℕ) : ℝ :=
  2*2^(d+1)*(1+2*((k:ℝ)+1))+2*(k:ℝ)*rowCap d k

theorem first_layer_error (d : ℕ) {cs : List ℕ} {a n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid (a::cs) n) (b : All (Band T D) (a::cs) n) :
    |correction cs a n-(rowCorrections d (a::cs) n).headD 0-firstLayer d (a::cs) n| *
      T^(d+1) ≤ firstLayerCap d cs.length := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  have hn := vp v
  have ha := vp hv
  have hp : 0 < T := by linarith
  have hr := (le_div_iff₀ ha).mp b.1.1
  let es := rowCorrections d cs a
  let K := rowCap d cs.length
  have hk : 0 ≤ K := rowCap_nonneg _ _
  have h₁ := depth_column_bound (d+1) ht hv b.2 (K := 1+2*((cs.length:ℝ)+1)) le_rfl n
  have h₂ := approx_column_bound (d+1) d ht hk hv (row_corrections_bound d ht hv b.2) n
  change |correction cs a n-approxColumn d cs a n es/n-layerTerm d cs a n es/n| * _ ≤ _
  rw [sub_sub,← add_div,← approx_column_next,← column_correction hv,← sub_div,abs_div,
    abs_of_pos hn,div_mul_eq_mul_div,div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (depthColumn (d+1) cs a n) _)
    (pow_nonneg hp.le _)).trans ?_
  rw [add_mul]
  have h₃ := mul_le_mul_of_nonneg_right h₂ hp.le
  rw [mul_assoc,← pow_succ] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (2:ℝ)^(d+1)*(1+2*((cs.length:ℝ)+1)) by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hr (show 0 ≤ (cs.length:ℝ)*K by positivity)
  unfold firstLayerCap
  dsimp only [es,K] at *
  linarith only [h₁,h₃,h₄,h₅]

def feedbackCap (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => firstLayerCap d k+2*(k:ℝ)*rowCap d (k+1)

theorem layer_feedback_bound (d : ℕ) {cs : List ℕ} {a : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid cs a) (b : All (Band T D) cs a) (n : ℕ) :
    |depthColumn (d+2) cs a n - approxColumn (d+2) cs a n (rowCorrections d cs a)
      + (a:ℝ)*frac a n*firstLayer d cs a| * T^(d+1) ≤ feedbackCap d cs.length*a := by
  cases cs with
  | nil => simp [depthColumn,approxColumn,firstLayer,feedbackCap]
  | cons c cs =>
    have hv := valid_up v.2.2 (Nat.sub_le c 1)
    have ha := vp v
    have hc := vp hv
    have hp : 0 < T := by linarith
    have hr := (le_div_iff₀ hc).mp b.1.1
    let es := rowCorrections d (c::cs) a
    let K := rowCap d (cs.length+1)
    have hk : 0 ≤ K := rowCap_nonneg _ _
    have h₁ := first_layer_error d ht v b
    have h₂ := approx_column_bound (d+1) d ht hk hv (row_corrections_bound d ht v b).2 (n%a)
    obtain ⟨hf,hf'⟩ := frac_mem ha n
    have eq : depthColumn (d+2) (c::cs) a n - approxColumn (d+2) (c::cs) a n es
        + (a:ℝ)*frac a n*firstLayer d (c::cs) a =
        -(a:ℝ)*frac a n*(correction cs c a-es.headD 0-firstLayer d (c::cs) a) +
        (depthColumn (d+1) cs c (n%a)-approxColumn (d+1) cs c (n%a) es.tail) := by
      rw [depthColumn,approxColumn]
      ring
    rw [eq]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le _)).trans ?_
    rw [add_mul,abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_nonneg hf,mul_assoc]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha.le hf)
    have h₄ := mul_le_mul_of_nonneg_right h₂ hp.le
    rw [mul_assoc,← pow_succ] at h₄
    have h₅ := mul_le_mul_of_nonneg_left hr (show 0 ≤ (cs.length:ℝ)*K by positivity)
    have h₆ := mul_le_mul_of_nonneg_left hf'.le (mul_nonneg ha.le
      (show 0 ≤ firstLayerCap d cs.length by unfold firstLayerCap; have := rowCap_nonneg d cs.length; positivity))
    rw [List.length_cons,feedbackCap]
    dsimp only [es,K] at *
    linarith only [h₃,h₄,h₅,h₆]

def frozenPairCap (d k : ℕ) := 2*((2:ℝ)^(d+2)*(1+2*((k:ℝ)+1))+feedbackCap d k)

theorem layer_pair_error (d : ℕ) {cs : List ℕ} {a n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid (a::cs) n) (b : All (Band T D) (a::cs) n) :
    |correction cs a n-(rowCorrections d (a::cs) n).headD 0-layerPair d cs a n| *
      T^(d+2) ≤ frozenPairCap d cs.length := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  have hn := vp v
  have ha := vp hv
  have hp : 0 < T := by linarith
  have hr := (le_div_iff₀ ha).mp b.1.1
  let es := rowCorrections d cs a
  have h₁ := depth_column_bound (d+2) ht hv b.2 (K := 1+2*((cs.length:ℝ)+1)) le_rfl n
  have h₂ := mul_le_mul_of_nonneg_right (layer_feedback_bound d ht hv b.2 n) hp.le
  rw [mul_assoc,← pow_succ] at h₂
  have eq : correction cs a n-(rowCorrections d (a::cs) n).headD 0-layerPair d cs a n =
      ((column cs a n-depthColumn (d+2) cs a n)+
      (depthColumn (d+2) cs a n-approxColumn (d+2) cs a n es+(a:ℝ)*frac a n*firstLayer d cs a))/n := by
    rw [← column_correction hv,approx_column_next (d+1),approx_column_next d]
    change column cs a n/n-approxColumn d cs a n es/n-layerPair d cs a n = _
    unfold layerPair es
    ring
  rw [eq,abs_div,abs_of_pos hn,div_mul_eq_mul_div,div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le _)).trans ?_
  rw [add_mul]
  have hf : 0 ≤ feedbackCap d cs.length :=
    nonneg_of_mul_nonneg_left (le_trans (mul_nonneg (abs_nonneg _) (pow_nonneg hp.le _))
      (layer_feedback_bound d ht hv b.2 n)) ha
  have h₃ := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (2:ℝ)^(d+2)*(1+2*((cs.length:ℝ)+1))+feedbackCap d cs.length by positivity)
  unfold frozenPairCap es
  linarith only [h₁,h₂,h₃]

def layersCap (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => frozenPairCap d k + layersCap d k

theorem layer_total_error (d : ℕ) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid cs n) (b : All (Band T D) cs n) :
    |errorSum cs n-(rowCorrections d cs n).sum-layerTotal d cs n| * T^(d+2) ≤
      layersCap d cs.length := by
  induction cs generalizing n with
  | nil => simp [errorSum,rowCorrections,layerTotal,layersCap]
  | cons a cs ih =>
    have h₁ := layer_pair_error d ht v b
    have h₂ := ih (valid_up v.2.2 (Nat.sub_le a 1)) b.2
    have hp : 0 < T := by linarith
    have eq : errorSum (a::cs) n-(rowCorrections d (a::cs) n).sum-layerTotal d (a::cs) n =
        (correction cs a n-(rowCorrections d (a::cs) n).headD 0-layerPair d cs a n)+
        (errorSum cs a-(rowCorrections d cs a).sum-layerTotal d cs a) := by
      simp only [errorSum,rowCorrections,List.sum_cons,List.headD_cons,layerTotal]
      ring
    rw [eq,List.length_cons,layersCap]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hp.le _)).trans ?_
    rw [add_mul]
    exact add_le_add h₁ h₂

/-- Uniform cubic remainder for actual greedy systems. Both extra layers
use only depth-d corrections and the preceding column's first extra digit. -/
theorem frozen_layer_expansion (d : ℕ) (hd : 1 ≤ d) {cs : List ℕ} {n : ℕ} {T D : ℝ}
    (ht : 1 ≤ T) (v : Valid cs n) (b : All (Band T D) cs n) :
    |T^(d-1)*mean cs n-T^(d-1)*rowApproxMean d cs n-T^(d-1)*layerTotal d cs n| ≤
      layersCap d cs.length/T^3 := by
  have hp : 0 < T := by linarith
  rw [rowApproxMean,signed_total cs n v]
  rw [show T^(d-1)*((ratioSum cs n-((cs.length:ℝ)+1))/2+errorSum cs n)-
      T^(d-1)*((ratioSum cs n-((cs.length:ℝ)+1))/2+(rowCorrections d cs n).sum)-
      T^(d-1)*layerTotal d cs n =
      (errorSum cs n-(rowCorrections d cs n).sum-layerTotal d cs n)*T^(d-1) by ring,
      abs_mul,abs_of_nonneg (pow_nonneg hp.le _),le_div_iff₀ (pow_pos hp _),
      mul_assoc,← pow_add,show (d-1)+3=d+2 by omega]
  exact layer_total_error d ht v b

end Coins
