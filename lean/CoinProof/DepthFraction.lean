import CoinProof.DepthSmooth

noncomputable section
namespace Coins
open Filter Asymptotics Topology

/-- Descend from the active fraction by r levels. The digit at step r is
a_(d-r,j) multiplied by ε. R r is the normalized ratio at j-d+r+1. -/
def earlierFraction (ε x : ℝ) (a R : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | r+1 => (a r + ε*earlierFraction ε x a R r)/R r

/-- Sensitivity after removing the factor ε^r. U is the derivative of R
with its common factor ε^d removed. -/
def earlierSensitivity (d : ℕ) (ε x δ : ℝ) (a R U : ℕ → ℝ) : ℕ → ℝ
  | 0 => δ
  | r+1 => (earlierSensitivity d ε x δ a R U r -
      ε^(d-(r+1))*earlierFraction ε x a R (r+1)*U r)/R r

theorem earlier_fraction_derivative (d : ℕ) (ε δ : ℝ) (a : ℕ → ℝ)
    (x : ℝ → ℝ) (R : ℝ → ℕ → ℝ) (U : ℕ → ℝ) (z : ℝ)
    (hx : HasDerivAt x δ z) {r : ℕ} (hr : r ≤ d)
    (hR : ∀ i < r, HasDerivAt (fun w => R w i) (ε^d*U i) z)
    (hn : ∀ i < r, R z i ≠ 0) :
    HasDerivAt (fun w => earlierFraction ε (x w) a (R w) r)
      (ε^r*earlierSensitivity d ε (x z) δ a (R z) U r) z := by
  induction r with
  | zero => simpa [earlierFraction,earlierSensitivity] using hx
  | succ r ih =>
    have hh := ih (by omega) (fun i hi => hR i (by omega)) (fun i hi => hn i (by omega))
    have nz := hn r (by omega)
    have h := ((hh.const_mul ε).const_add (a r)).div (hR r (by omega)) nz
    simp only [earlierFraction,earlierSensitivity]
    convert h using 1
    have e : ε^d=ε^(r+1)*ε^(d-(r+1)) := by rw [← pow_add,Nat.add_sub_of_le hr]
    rw [e,pow_succ ε r]
    field_simp

variable {α : Type*} (l : Filter α) (ε x : α → ℝ) (a R : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hx : x =O[l] fun _ => (1:ℝ))
    (ha : ∀ i, (fun z => a z i) =O[l] fun _ => (1:ℝ))
    (hR : ∀ i, (fun z => R z i-1) =O[l] ε)

include he hx ha hR in
theorem earlier_fraction_bound (r : ℕ) :
    (fun z => earlierFraction (ε z) (x z) (a z) (R z) r) =O[l] fun _ => (1:ℝ) := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    have ht : Tendsto (fun z => R z r) l (nhds 1) := by
      simpa only [zero_add,sub_add_cancel] using
        ((hR r).trans_tendsto he).add (tendsto_const_nhds (x := (1:ℝ)))
    have hh := (ha r).add (by simpa only [one_mul] using (he.isBigO_one ℝ).mul ih :
      (fun z => ε z * earlierFraction (ε z) (x z) (a z) (R z) r) =O[l] fun _ => (1:ℝ))
    simpa only [earlierFraction,div_eq_mul_inv,one_mul] using
      hh.mul ((ht.inv₀ one_ne_zero).isBigO_one ℝ)

include he hx ha hR in
theorem earlier_sensitivity_error (d : ℕ) (δ : ℝ) (U : α → ℕ → ℝ)
    (hU : ∀ i, (fun z => U z i) =O[l] fun _ => (1:ℝ)) {r : ℕ} (hr : r < d) :
    (fun z => earlierSensitivity d (ε z) (x z) δ (a z) (R z) (U z) r-δ) =O[l] ε := by
  induction r with
  | zero => simpa only [earlierSensitivity,sub_self] using isBigO_zero ε l
  | succ r ih =>
    have ht : Tendsto (fun z => R z r) l (nhds 1) := by
      simpa only [zero_add,sub_add_cancel] using
        ((hR r).trans_tendsto he).add (tendsto_const_nhds (x := (1:ℝ)))
    have hb := small_power l ε (he.eventually (Metric.ball_mem_nhds 0
      (by norm_num : (0:ℝ)<1)) |>.mono fun z hz => by
        simpa [Metric.mem_ball,Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz)))
      (show 0 < d-(r+1) by omega)
    have hf := earlier_fraction_bound l ε x a R he hx ha hR (r+1)
    have hh := ((ih (by omega)).sub (by simpa only [mul_one] using (hb.mul hf).mul (hU r) :
      (fun z => ε z^(d-(r+1))*earlierFraction (ε z) (x z) (a z) (R z) (r+1)*U z r)
        =O[l] ε)).sub ((hR r).const_mul_left δ)
    have hi := hh.mul ((ht.inv₀ one_ne_zero).isBigO_one ℝ)
    simp only [mul_one] at hi
    apply hi.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [ht.eventually_ne one_ne_zero] with z hz
    rw [earlierSensitivity]
    field_simp
    ring

/-- Differentiate the scaled first partial in a second active direction. -/
def earlierMixed (d : ℕ) (ε x δ η : ℝ) (a R U V W : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => (earlierMixed d ε x δ η a R U V W r -
      ε^(d-(r+1))*(ε^(r+1)*earlierSensitivity d ε x η a R V (r+1)*U r+
        earlierFraction ε x a R (r+1)*W r) -
      earlierSensitivity d ε x δ a R U (r+1)*(ε^d*V r))/R r

theorem earlier_sensitivity_derivative (d : ℕ) (ε δ η : ℝ) (a : ℕ → ℝ)
    (x : ℝ → ℝ) (R U : ℝ → ℕ → ℝ) (V W : ℕ → ℝ) (z : ℝ)
    (hx : HasDerivAt x η z) {r : ℕ} (hr : r ≤ d)
    (hR : ∀ i < r, HasDerivAt (fun w => R w i) (ε^d*V i) z)
    (hU : ∀ i < r, HasDerivAt (fun w => U w i) (W i) z)
    (hn : ∀ i < r, R z i ≠ 0) :
    HasDerivAt (fun w => earlierSensitivity d ε (x w) δ a (R w) (U w) r)
      (earlierMixed d ε (x z) δ η a (R z) (U z) V W r) z := by
  induction r with
  | zero => exact hasDerivAt_const _ _
  | succ r ih =>
    have hh := ih (by omega) (fun i hi => hR i (by omega)) (fun i hi => hU i (by omega))
      (fun i hi => hn i (by omega))
    have nz := hn r (by omega)
    have hf := earlier_fraction_derivative d ε η a x R V z hx hr hR hn
    have h := (hh.sub ((hf.const_mul (ε^(d-(r+1)))).mul (hU r (by omega)))).div
      (hR r (by omega)) nz
    simp only [Pi.mul_apply,Pi.sub_apply] at h
    simp only [earlierMixed,earlierSensitivity] at *
    convert h using 1
    field_simp

include he hx ha hR in
theorem earlier_mixed_error (d : ℕ) (δ η : ℝ) (U V W : α → ℕ → ℝ)
    (hU : ∀ i, (fun z => U z i) =O[l] fun _ => (1:ℝ))
    (hV : ∀ i, (fun z => V z i) =O[l] fun _ => (1:ℝ))
    (hW : ∀ i, (fun z => W z i) =O[l] fun _ => (1:ℝ))
    {r : ℕ} (hr : r < d) :
    (fun z => earlierMixed d (ε z) (x z) δ η (a z) (R z) (U z) (V z) (W z) r) =O[l] ε := by
  have hb : ∀ᶠ z in l, |ε z| ≤ 1 :=
    (he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))).mono fun z hz => by
      simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  induction r with
  | zero => exact isBigO_zero ε l
  | succ r ih =>
    have ht : Tendsto (fun z => R z r) l (nhds 1) := by
      simpa only [zero_add,sub_add_cancel] using
        ((hR r).trans_tendsto he).add (tendsto_const_nhds (x := (1:ℝ)))
    have hs (c : ℝ) (Y : α → ℕ → ℝ) (hY : ∀ i, (fun z => Y z i) =O[l] fun _ => (1:ℝ)) :
        (fun z => earlierSensitivity d (ε z) (x z) c (a z) (R z) (Y z) (r+1)) =O[l]
          fun _ => (1:ℝ) := by
      have h := earlier_sensitivity_error l ε x a R he hx ha hR d c Y hY hr
      simpa only [sub_add_cancel] using
        (h.trans (he.isBigO_one ℝ)).add (isBigO_const_const c one_ne_zero l)
    have hf := earlier_fraction_bound l ε x a R he hx ha hR (r+1)
    have hp := (small_power l ε hb (show 0<r+1 by omega)).trans (he.isBigO_one ℝ)
    have h₁ := ((hp.mul (hs η V hV)).mul (hU r))
    have h₂ := hf.mul (hW r)
    simp only [one_mul] at h₁ h₂
    have h₃ := (small_power l ε hb (show 0<d-(r+1) by omega)).mul (h₁.add h₂)
    have h₄ := (hs δ U hU).mul ((small_power l ε hb (show 0<d by omega)).mul (hV r))
    simp only [one_mul,mul_one] at h₃ h₄
    simpa only [earlierMixed,div_eq_mul_inv,mul_one] using
      (((ih (by omega)).sub h₃).sub h₄).mul ((ht.inv₀ one_ne_zero).isBigO_one ℝ)

end Coins
