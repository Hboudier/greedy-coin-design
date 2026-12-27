import CoinProof.Oscillation
import CoinProof.Limit

noncomputable section
namespace Coins
open Filter

private def competitiveB (m : ℕ) : ℝ := 2^m*(2*(m:ℝ)+3)
private def competitiveE (m : ℕ) : ℝ :=
  (m+1 : ℝ) + 2*(2^(m+1)-2)*(m+1:ℝ)*competitiveB m^m

theorem competitive_energy {n : ℕ} {cs : List ℕ} {t : ℝ} (ht : 1 ≤ t)
    (v : Valid cs n) (root : t^(cs.length+1) = n)
    (cost : mean cs n ≤ (cs.length+1:ℝ)*t) :
    0 ≤ energy t cs n ∧ energy t cs n ≤
      2*mean cs n-(cs.length+1:ℝ)*t+competitiveE cs.length ∧
    spread t cs n ^ 2 ≤ 2*(competitiveB cs.length+1)*t*energy t cs n := by
  have hp : 0 < t := by linarith
  have hB : 0 ≤ competitiveB cs.length := by unfold competitiveB; positivity
  have cap : All (fun x => x ≤ competitiveB cs.length*t) cs n := by
    apply (ratio_cap v).imp
    intro x hx
    apply hx.trans
    unfold competitiveB
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [cost,ht]) (by positivity)
  have hlo := lower_ratios hp hB v root cap
  have he := rough_error hp (pow_nonneg hB _) v hlo
  let C := (2^(cs.length+1)-2)*competitiveB cs.length^cs.length
  have hpow : (2:ℝ) ≤ 2^(cs.length+1) := le_self_pow₀ (by norm_num) (by omega)
  have hC : 0 ≤ C := mul_nonneg (sub_nonneg.mpr hpow) (pow_nonneg hB _)
  have hE : -C*(cs.length+1:ℝ) ≤ errorSum cs n := by
    apply (mul_le_mul_iff_left₀ hp).mp
    have H := mul_le_mul_of_nonneg_left cost hC
    unfold C at H ⊢
    linarith only [he,H]
  obtain ⟨hl,hu⟩ := energy_bounds hp hB v cap
  refine ⟨hl,?_,hu⟩
  rw [root_energy hp v root]
  unfold competitiveE
  unfold C at hE
  linarith only [signed_total cs n v,hE]

private theorem ratioSum_spread (t : ℝ) (cs : List ℕ) (n : ℕ) :
    |ratioSum cs n-(cs.length+1:ℝ)*t| ≤ (cs.length+1:ℝ)*spread t cs n := by
  induction cs generalizing n with
  | nil => simp [ratioSum,spread]
  | cons a cs ih =>
    rw [ratioSum,spread,List.length_cons]
    push_cast
    rw [show (n:ℝ)/a+ratioSum cs a-((cs.length:ℝ)+1+1)*t =
      ((n:ℝ)/a-t)+(ratioSum cs a-(cs.length+1:ℝ)*t) by ring]
    linarith only [abs_add_le ((n:ℝ)/a-t) (ratioSum cs a-(cs.length+1:ℝ)*t),ih a,
      le_max_left |(n:ℝ)/a-t| (spread t cs a),
      mul_le_mul_of_nonneg_left (le_max_right |(n:ℝ)/a-t| (spread t cs a))
        (show 0 ≤ (cs.length+1:ℝ) by positivity)]

private theorem phaseSum_bound {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    0 ≤ phaseSum cs n ∧ phaseSum cs n ≤ (cs.length:ℝ)/4 := by
  induction cs generalizing n with
  | nil => simp [phaseSum]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    obtain ⟨h₁,h₂⟩ := ih hv
    obtain ⟨hl,hu⟩ := frac_mem (vp hv) n
    have h₃ : 0 ≤ P (frac a n) := mul_nonneg hl (by linarith)
    have h₄ : P (frac a n) ≤ 1/4 := by unfold P; nlinarith only [sq_nonneg (frac a n-1/2)]
    rw [phase_cons,List.length_cons]
    push_cast
    exact ⟨add_nonneg h₃ h₁,by linarith only [h₂,h₄]⟩

theorem close_ratios_cost {n : ℕ} {cs : List ℕ} {t : ℝ} (ht : 1 ≤ t)
    (v : Valid cs n) (root : t^(cs.length+1) = n)
    (h : spread t cs n ≤ t/2) :
    |mean cs n-(cs.length+1:ℝ)*t/2| ≤
      2*errK cs.length+(cs.length+1:ℝ)*(spread t cs n+2) := by
  let D := spread t cs n
  have hp : 0 < t := by linarith
  have hD : 0 ≤ D := spread_nn _ _ _
  have hb : All (Band t D) cs n := (spread_le.mp (le_refl D)).imp fun x hx => by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact ⟨by linarith only [h,hl],by linarith only [h,hu,ht],hx⟩
  have hK : 0 ≤ errK cs.length := by unfold errK; positivity
  have herr := approx_cost hp hD v hb root
  have he : |mean cs n-(ratioSum cs n-(cs.length+1:ℝ))/2+phaseSum cs n/2| ≤ 2*errK cs.length := by
    apply le_trans _ (show errK cs.length*(D+1)/t ≤ 2*errK cs.length from ?_)
    · rw [root_energy hp v root] at herr
      convert herr using 2 <;> ring
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (show D+1 ≤ 2*t by linarith only [h,ht]) hK]
  have hS := abs_le.mp (ratioSum_spread t cs n)
  have hP := phaseSum_bound v
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith only [hS.1,hS.2,hP.1,hP.2,he₁,he₂,show (0:ℝ) ≤ cs.length by positivity,
      mul_nonneg hD (show 0 ≤ (cs.length+1:ℝ) by positivity)]

/-- For fixed k, optimal cost to leading order is equivalent to all ratios
being balanced to leading order. The spread controls all ratios at once. -/
theorem near_optimal_iff (m : ℕ) (N : ℕ → ℕ) (cs : ℕ → List ℕ) (t : ℕ → ℝ)
    (ht : ∀ i, 1 ≤ t i) (hv : ∀ i, Valid (cs i) (N i))
    (hl : ∀ i, (cs i).length = m) (root : ∀ i, t i^(m+1) = N i)
    (growth : Tendsto t atTop atTop) :
    Tendsto (fun i => mean (cs i) (N i)/t i) atTop (nhds ((m+1:ℝ)/2)) ↔
      Tendsto (fun i => spread (t i) (cs i) (N i)/t i) atTop (nhds 0) := by
  have hK : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hB : 0 < 2*(competitiveB m+1) := by unfold competitiveB; positivity
  constructor
  · intro hc
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let d := min ((m+1:ℝ)/2) (ε^2/(8*(competitiveB m+1)))
    have hd : 0 < d := lt_min (by positivity) (div_pos (sq_pos_of_pos he) (by linarith))
    filter_upwards [Metric.tendsto_nhds.mp hc d hd,
      growth.eventually (eventually_gt_atTop (competitiveE m/d))] with i hi hb
    rw [Real.dist_eq] at hi ⊢
    rw [sub_zero,abs_of_nonneg (div_nonneg (spread_nn _ _ _) (by linarith [ht i]))]
    have hp : 0 < t i := by linarith [ht i]
    have hcost : mean (cs i) (N i) ≤ (m+1:ℝ)*t i := by
      have hh := (abs_lt.mp hi).2
      have hh' : mean (cs i) (N i)/t i ≤ m+1 := by
        linarith only [hh,min_le_left ((m+1:ℝ)/2) (ε^2/(8*(competitiveB m+1)))]
      exact (div_le_iff₀ hp).mp hh'
    have hroot : t i^((cs i).length+1) = N i := by rw [hl]; exact root i
    have heq := competitive_energy (ht i) (hv i) hroot (by rwa [hl])
    rw [hl] at heq
    have hd' : competitiveE m < d*t i := by
      rw [div_lt_iff₀ hd] at hb
      linarith only [hb]
    have hh := mul_lt_mul_of_pos_right (abs_lt.mp hi).2 hp
    rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at hh
    have hz : energy (t i) (cs i) (N i) < 3*d*t i := by
      linarith only [heq.2.1,hd',hh]
    have H : spread (t i) (cs i) (N i)^2 < (ε*t i)^2 := by
      apply lt_of_le_of_lt heq.2.2
      have h := mul_lt_mul_of_pos_left hz (mul_pos hB hp)
      have hd₂ := min_le_right ((m+1:ℝ)/2) (ε^2/(8*(competitiveB m+1)))
      rw [le_div_iff₀ (by linarith : 0 < 8*(competitiveB m+1))] at hd₂
      nlinarith only [h,mul_le_mul_of_nonneg_right hd₂ (sq_nonneg (t i)),
        mul_nonneg (mul_nonneg hd.le (show 0 ≤ competitiveB m+1 by linarith only [hB]))
          (sq_nonneg (t i))]
    rw [div_lt_iff₀ hp]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg he.le hp.le) H
  · intro hs
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let d := min (1/2) (ε/(2*((m:ℝ)+1)))
    have hd : 0 < d := lt_min (by norm_num) (div_pos he (by positivity))
    filter_upwards [Metric.tendsto_nhds.mp hs d hd,
      growth.eventually (eventually_gt_atTop ((2*errK m+2*(m+1:ℝ))/(ε/2)))] with i hi hb
    have hp : 0 < t i := by linarith [ht i]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (spread_nn _ _ _) hp.le)] at hi
    have hh : spread (t i) (cs i) (N i) ≤ t i/2 := by
      have H := (div_le_iff₀ hp).mp (hi.le.trans (min_le_left _ _))
      linarith only [H]
    have hroot : t i^((cs i).length+1) = N i := by rw [hl]; exact root i
    have H := close_ratios_cost (ht i) (hv i) hroot hh
    rw [hl] at H
    rw [Real.dist_eq,show mean (cs i) (N i)/t i-(m+1:ℝ)/2 =
      (mean (cs i) (N i)-(m+1:ℝ)*t i/2)/t i by field_simp,
      abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    have hD := ((div_lt_iff₀ hp).mp (hi.trans_le (min_le_right _ _)))
    have hP := mul_lt_mul_of_pos_left hD hK
    have ee : ((m:ℝ)+1)*(ε/(2*((m:ℝ)+1))*t i) = (ε/2)*t i := by
      field_simp
    rw [ee] at hP
    have he' := (div_lt_iff₀ (by linarith : 0 < ε/2)).mp hb
    linarith only [H,hP,he']


/-- Relative cost compared with the exact optimum characterizes balanced ratios. -/
theorem relative_near_optimal_iff (m : ℕ) (N : ℕ → ℕ)
    (cs ws : ℕ → List ℕ) (t : ℕ → ℝ)
    (ht : ∀ i, 1 ≤ t i) (hv : ∀ i, Valid (cs i) (N i))
    (hl : ∀ i, (cs i).length = m) (root : ∀ i, t i^(m+1) = N i)
    (growth : Tendsto t atTop atTop) (hw : ∀ i, Optimal (N i) (m+1) (ws i)) :
    Tendsto (fun i => mean (cs i) (N i)/mean (ws i) (N i)) atTop (nhds 1) ↔
      Tendsto (fun i => spread (t i) (cs i) (N i)/t i) atTop (nhds 0) := by
  let k := (m+1:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have size {w : List ℕ} {n : ℕ} (H : Valid w n) : w.length+1 ≤ n := by
    induction w generalizing n with
    | nil => exact H
    | cons a w ih => have hw := ih H.2.2; have ha := H.2.1; simp only [List.length_cons]; omega
  have hn (i : ℕ) : m+1 ≤ N i := by simpa only [(hw i).2.1] using size (hw i).1
  have h := leading_limit N (fun _ => m+1) t ws (fun _ => Nat.succ_pos m) hn ht root hw growth
  have ho : Tendsto (fun i => mean (ws i) (N i)/t i) atTop (nhds (k/2)) := by
    have H := h.mul_const (k/2)
    convert H using 1
    · funext i
      simp only [Nat.cast_add,Nat.cast_one]
      change mean (ws i) (N i)/t i = mean (ws i) (N i)/(k*t i/2)*(k/2)
      have hti : 0 < t i := by linarith [ht i]
      field_simp
    · ring
  rw [← near_optimal_iff m N cs t ht hv hl root growth]
  constructor
  · intro H
    have hprod := H.mul ho
    have he : ∀ᶠ i in atTop, 0 < mean (ws i) (N i)/t i := by
      filter_upwards [Metric.tendsto_nhds.mp ho (k/2) (by linarith)] with i hi
      rw [Real.dist_eq] at hi
      linarith only [(abs_lt.mp hi).1]
    have hprod' : Tendsto (fun i => mean (cs i) (N i)/t i) atTop (nhds (1*(k/2))) := by
      apply hprod.congr'
      filter_upwards [he] with i hi
      have hh : mean (ws i) (N i) ≠ 0 := by
        intro hz
        rw [hz,zero_div] at hi
        linarith
      field_simp
    simpa [k] using hprod'
  · intro H
    have H' := H.div ho (by linarith : k/2 ≠ 0)
    have H'' : Tendsto (fun i => mean (cs i) (N i)/mean (ws i) (N i)) atTop
        (nhds ((k/2)/(k/2))) := by
      apply H'.congr'
      filter_upwards with i
      change (mean (cs i) (N i)/t i)/(mean (ws i) (N i)/t i) =
        mean (cs i) (N i)/mean (ws i) (N i)
      have hti : 0 < t i := by linarith [ht i]
      by_cases hw0 : mean (ws i) (N i) = 0
      · simp [hw0]
      · field_simp
    simpa [div_self (by linarith : k/2 ≠ 0)] using H''

end Coins
