import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section
namespace Coins
open Finset Filter Asymptotics Topology

/-- Forward substitution for a strictly lower triangular recurrence. -/
def triangularSolve (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  b j + ∑ i : Fin j, a j i * triangularSolve a b i
termination_by j
decreasing_by exact i.isLt

/-- Coordinate differentiation preserves the triangular recurrence. The
new source is the derivative of the old source plus the derivative of the
coefficient matrix applied to the old solution. -/
theorem triangular_solve_derivative {a : ℝ → ℕ → ℕ → ℝ} {b : ℝ → ℕ → ℝ}
    {da : ℕ → ℕ → ℝ} {db : ℕ → ℝ} {x : ℝ}
    (ha : ∀ j i, i < j → HasDerivAt (fun z => a z j i) (da j i) x)
    (hb : ∀ j, HasDerivAt (fun z => b z j) (db j) x) (j : ℕ) :
    HasDerivAt (fun z => triangularSolve (a z) (b z) j)
      (triangularSolve (a x)
        (fun k => db k + ∑ i : Fin k, da k i * triangularSolve (a x) (b x) i) j) x := by
  let s := triangularSolve (a x) (b x)
  let d := triangularSolve (a x) (fun k => db k + ∑ i : Fin k, da k i * s i)
  change HasDerivAt _ (d j) x
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hprod (i : Fin j) :
        HasDerivAt (fun z => a z j i * triangularSolve (a z) (b z) i)
          (da j i*s i+a x j i*d i) x := by
      exact (ha j i i.isLt).mul (ih i i.isLt)
    have hs := HasDerivAt.fun_sum
      (u := (univ : Finset (Fin j))) (fun i _ => hprod i)
    convert (hb j).add hs using 1
    · funext z
      rw [triangularSolve]
      rfl
    · change d j = _
      rw [show d j = db j + (∑ i : Fin j,da j i * s i) +
        ∑ i : Fin j,a x j i*d i by exact triangularSolve.eq_1 ..]
      rw [sum_add_distrib]
      ring

/-- A perturbation of fixed-depth forward substitution is uniformly small.
The filter may vary the root, the coefficient array, and all interpolation
coordinates simultaneously. -/
theorem triangular_solve_perturbation {α : Type*} (l : Filter α)
    (e : α → ℝ) (a : α → ℕ → ℕ → ℝ) (b : α → ℕ → ℝ)
    (a₀ : ℕ → ℕ → ℝ) (b₀ : ℕ → ℝ)
    (he : e =O[l] fun _ => (1:ℝ))
    (ha : ∀ j i, i < j → (fun x => a x j i-a₀ j i) =O[l] e)
    (hb : ∀ j, (fun x => b x j-b₀ j) =O[l] e) (j : ℕ) :
    (fun x => triangularSolve (a x) (b x) j-triangularSolve a₀ b₀ j) =O[l] e := by
  let s (x : α) := triangularSolve (a x) (b x)
  let r := triangularSolve a₀ b₀
  change (fun x => s x j-r j) =O[l] e
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hprod (i : Fin j) :
        (fun x => a x j i*s x i-a₀ j i*r i) =O[l] e := by
      have ha' := (ha j i i.isLt).trans he
      have ab : (fun x => a x j i) =O[l] (fun _ => (1:ℝ)) := by
        convert ha'.add (isBigO_const_const (a₀ j i) one_ne_zero l) using 1
        funext x
        ring
      have h₁ : (fun x => a x j i*(s x i-r i)) =O[l] e := by
        simpa only [one_mul] using ab.mul (ih i i.isLt)
      have h₂ : (fun x => (a x j i-a₀ j i)*r i) =O[l] e := by
        simpa only [mul_one] using
          (ha j i i.isLt).mul (isBigO_const_const (r i) (one_ne_zero : (1:ℝ) ≠ 0) l)
      have hh := h₁.add h₂
      convert hh using 1
      funext x
      ring
    have hs : (fun x => ∑ i : Fin j, (a x j i*s x i-a₀ j i*r i)) =O[l] e :=
      IsBigO.sum fun i _ => hprod i
    convert (hb j).add hs using 1
    funext x
    rw [show s x j = b x j+∑ i : Fin j,a x j i*s x i by exact triangularSolve.eq_1 ..,
      show r j = b₀ j+∑ i : Fin j,a₀ j i*r i by exact triangularSolve.eq_1 ..,sum_sub_distrib]
    ring

private def predecessorCoefficient (j i : ℕ) : ℝ := if i+1=j then 1 else 0

private def impulse (p j : ℕ) : ℝ := if j=p then 1 else 0

private theorem predecessor_solution (p j : ℕ) :
    triangularSolve predecessorCoefficient (impulse p) j = if p≤j then 1 else 0 := by
  induction j with
  | zero => rw [triangularSolve]; simp [impulse,eq_comm]
  | succ j ih =>
    rw [triangularSolve,Fin.sum_univ_castSucc]
    have hz : (∑ i : Fin j, predecessorCoefficient (j+1) i.castSucc *
        triangularSolve predecessorCoefficient (impulse p) i.castSucc) = 0 := by
      apply sum_eq_zero
      intro i _
      have hn : (i:ℕ)+1 ≠ j+1 := by have := i.isLt; omega
      change (if (i:ℕ)+1=j+1 then (1:ℝ) else 0)*_ = 0
      rw [if_neg hn,zero_mul]
    rw [hz]
    simp only [Fin.val_last,predecessorCoefficient,ite_true,one_mul,zero_add,ih,impulse]
    by_cases h : p ≤ j
    · simp [h,show j+1 ≠ p by omega,show p ≤ j+1 by omega]
    · by_cases eq : j+1=p
      · simp [h,eq]
      · simp [h,eq,show ¬ p ≤ j+1 by omega]

/-- Fixed digit coefficients with the interpolation term in column
`j` at predecessor `j-d`, in the normalized recurrence for Theorem 19. -/
def depthCoefficient (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ)
    (j i : ℕ) : ℝ :=
  a j i + if d < j ∧ i=j-d then ε^d*x j else 0

def normalizedCoinPrefix (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  triangularSolve (depthCoefficient d a ε x) (impulse 0) j

def normalizedCoinSensitivity (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ)
    (p j : ℕ) : ℝ :=
  triangularSolve (depthCoefficient d a ε x)
    (fun k => if k=p then normalizedCoinPrefix d a ε x (p-d) else 0) j

private theorem depth_coefficient_error {α : Type*} (l : Filter α)
    (d : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-predecessorCoefficient j i) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) (j i : ℕ) (hij : i<j) :
    (fun z => depthCoefficient d (a z) (ε z) (x z) j i-predecessorCoefficient j i) =O[l] ε := by
  by_cases h : d<j ∧ i=j-d
  · have hh : (fun z => ε z^d*x z j) =O[l] ε := by
      simpa only [mul_one] using hε.mul (hx j)
    convert (ha j i hij).add hh using 1
    funext z
    simp only [depthCoefficient,if_pos h]
    ring
  · simpa only [depthCoefficient,h,if_false,add_zero] using ha j i hij

/-- Uniform normalized scale of every coin prefix, including the forced
endpoint. Bounds hold along any filter controlling the root and all
interpolation coordinates at once. -/
theorem normalized_coin_prefix_error {α : Type*} (l : Filter α)
    (d : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : ε =O[l] fun _ => (1:ℝ)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) (j : ℕ) :
    (fun z => normalizedCoinPrefix d (a z) (ε z) (x z) j-1) =O[l] ε := by
  have hh := triangular_solve_perturbation l ε (fun z => depthCoefficient d (a z) (ε z) (x z))
    (fun _ => impulse 0) predecessorCoefficient (impulse 0) he
    (depth_coefficient_error l d ε a x hε ha hx) (by intro k; simpa only [sub_self] using isBigO_zero ε l) j
  simpa only [predecessor_solution,Nat.zero_le,if_true,normalizedCoinPrefix] using hh

/-- Every normalized partial derivative has leading coefficient one once
its coordinate enters the prefix, and leading coefficient zero earlier. -/
theorem normalized_coin_sensitivity_error {α : Type*} (l : Filter α)
    (d : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : ε =O[l] fun _ => (1:ℝ)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) (p j : ℕ) :
    (fun z => normalizedCoinSensitivity d (a z) (ε z) (x z) p j-(if p≤j then 1 else 0)) =O[l] ε := by
  have hh := triangular_solve_perturbation l ε (fun z => depthCoefficient d (a z) (ε z) (x z))
    (fun z k => if k=p then normalizedCoinPrefix d (a z) (ε z) (x z) (p-d) else 0)
    predecessorCoefficient (impulse p) he (depth_coefficient_error l d ε a x hε ha hx)
    (by
      intro k
      by_cases h : k=p
      · simpa only [impulse,h,if_true] using
          normalized_coin_prefix_error l d ε a x he hε ha hx (p-d)
      · simpa only [impulse,if_neg h,sub_self] using isBigO_zero ε l) j
  simpa only [predecessor_solution,normalizedCoinSensitivity] using hh

private theorem triangular_solve_scale (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    triangularSolve a (fun k => c*b k) j = c*triangularSolve a b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [triangularSolve.eq_1 a (fun k => c*b k) j,triangularSolve.eq_1 a b j]
    have hprod (i : Fin j) : a j i*triangularSolve a (fun k => c*b k) i =
        c*(a j i*triangularSolve a b i) := by
      rw [ih i i.isLt]
      ring
    simp_rw [hprod,← mul_sum]
    ring

private def depthCoefficientPartial (d : ℕ) (ε : ℝ) (p k i : ℕ) : ℝ :=
  if k=p ∧ i=k-d then ε^d else 0

private theorem depth_coefficient_partial {d : ℕ} (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ)
    {p : ℕ} (hp : d<p) (k i : ℕ) :
    HasDerivAt (fun z => depthCoefficient d a ε (Function.update x p z) k i)
      (depthCoefficientPartial d ε p k i) (x p) := by
  by_cases h : k=p ∧ i=k-d
  · obtain ⟨rfl,rfl⟩ := h
    simpa only [depthCoefficientPartial,depthCoefficient,hp,and_self,if_true,Function.update_self,id,mul_one] using
      (hasDerivAt_id (x k)).const_mul (ε^d) |>.const_add (a k (k-d))
  · by_cases h' : d<k ∧ i=k-d
    · have hk : k ≠ p := fun e => h ⟨e,h'.2⟩
      simpa only [depthCoefficientPartial,depthCoefficient,if_neg h,if_pos h',Function.update_of_ne hk] using
        hasDerivAt_const (x p) (a k i+ε^d*x k)
    · simpa only [depthCoefficientPartial,depthCoefficient,if_neg h,if_neg h',add_zero] using
        hasDerivAt_const (x p) (a k i)

private theorem sum_depth_partial {d : ℕ} (hd : 0 < d) {p : ℕ} (hp : d<p)
    (ε : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    (∑ i : Fin k, depthCoefficientPartial d ε p k i * f i) =
      ε^d*(if k=p then f (p-d) else 0) := by
  by_cases hk : k=p
  · subst k
    let i₀ : Fin p := ⟨p-d,by omega⟩
    rw [sum_eq_single i₀]
    · simp [depthCoefficientPartial,i₀]
    · intro i _ h
      have hn : (i:ℕ) ≠ p-d := fun e => h (Fin.ext e)
      simp [depthCoefficientPartial,hn]
    · simp
  · simp [depthCoefficientPartial,hk]

/-- Identify the normalized sensitivity with the actual partial derivative
of the smooth coin interpolant. -/
theorem normalized_coin_prefix_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : d<p) (j : ℕ) :
    HasDerivAt (fun z => normalizedCoinPrefix d a ε (Function.update x p z) j)
      (ε^d*normalizedCoinSensitivity d a ε x p j) (x p) := by
  let A (z : ℝ) := depthCoefficient d a ε (Function.update x p z)
  let A₀ := depthCoefficient d a ε x
  let Δ (k i : ℕ) : ℝ := depthCoefficientPartial d ε p k i
  have ha (k i : ℕ) (_ : i<k) : HasDerivAt (fun z => A z k i) (Δ k i) (x p) :=
    depth_coefficient_partial a ε x hp k i
  have hc : A (x p) = A₀ := by simp only [A,A₀,Function.update_eq_self]
  have hs (k : ℕ) :
      (0+∑ i : Fin k, Δ k i * normalizedCoinPrefix d a ε x i) =
        ε^d*(if k=p then normalizedCoinPrefix d a ε x (p-d) else 0) := by
    rw [zero_add]
    exact sum_depth_partial hd hp ε (normalizedCoinPrefix d a ε x) k
  have h := triangular_solve_derivative
    (a := A) (b := fun _ => impulse 0) (db := fun _ => 0) ha
    (fun k => hasDerivAt_const (x p) (impulse 0 k)) j
  change HasDerivAt _ _ _ at h
  rw [hc] at h
  change HasDerivAt (fun z => normalizedCoinPrefix d a ε (Function.update x p z) j)
    (triangularSolve A₀ (fun k => 0+∑ i : Fin k, Δ k i*normalizedCoinPrefix d a ε x i) j)
    (x p) at h
  simp_rw [hs,triangular_solve_scale] at h
  exact h

theorem small_power {α : Type*} (l : Filter α) (ε : α → ℝ)
    (hε : ∀ᶠ z in l, |ε z| ≤ 1) {r : ℕ} (hr : 0 < r) :
    (fun z => ε z ^ r) =O[l] ε := by
  refine IsBigO.of_bound 1 (hε.mono ?_)
  intro z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_pow,one_mul]
  simpa only [pow_one] using
    pow_le_pow_of_le_one (abs_nonneg (ε z)) hz (show 1 ≤ r by omega)

/-- Convert the prescribed digits of a column into its normalized
triangular coefficient. The lag-one digit is the top quotient. -/
def scaledDigitCoefficient (d : ℕ) (ε : ℝ) (digits : ℕ → ℕ → ℝ)
    (j i : ℕ) : ℝ :=
  if j-i≤d then digits j (j-i)*ε^(j-i) else 0

/-- On the fixed ratio band the top coefficient is one plus a reciprocal
error, and every lower digit coefficient contributes at most reciprocal
order. The digit bounds may hold uniformly over arbitrary input arrays. -/
theorem scaled_digit_coefficient_error {α : Type*} (l : Filter α) {d : ℕ} (hd : 0 < d)
    (ε : α → ℝ) (digits : α → ℕ → ℕ → ℝ)
    (hε : ∀ᶠ z in l, |ε z| ≤ 1)
    (top : ∀ j, (fun z => digits z j 1*ε z-1) =O[l] ε)
    (lower : ∀ j k, 2≤k → k≤d → (fun z => digits z j k*ε z) =O[l] (fun _ => (1:ℝ)))
    (j i : ℕ) (hij : i<j) :
    (fun z => scaledDigitCoefficient d (ε z) (digits z) j i-(if i+1=j then 1 else 0)) =O[l] ε := by
  by_cases h : i+1=j
  · have hl : j-i=1 := by omega
    simpa only [scaledDigitCoefficient,hl,if_pos (show 1≤d by omega),if_pos h,pow_one] using top j
  · by_cases hk : j-i≤d
    · have hlag : 2≤j-i := by omega
      have hh := (lower j (j-i) hlag hk).mul
        (small_power l ε hε (show 0<j-i-1 by omega))
      have he : ∀ z, ε z ^ (j-i) = ε z*ε z^(j-i-1) := by
        intro z
        conv_lhs => rw [show j-i=1+(j-i-1) by omega,pow_add,pow_one]
      simpa only [scaledDigitCoefficient,if_pos hk,if_neg h,sub_zero,he,mul_assoc,one_mul] using hh
    · simpa only [scaledDigitCoefficient,if_neg hk,if_neg h,sub_zero] using isBigO_zero ε l

/-- Coordinate derivative of the normalized endpoint residual `C` in
Theorem 19. Dividing the endpoint error by the active scale removes
exactly the factor `ε^d` from the coin derivative. -/
theorem normalized_endpoint_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) {ε : ℝ} (he : ε ≠ 0) (x : ℕ → ℝ)
    {p : ℕ} (hp : d<p) (j : ℕ) (target : ℝ) :
    HasDerivAt (fun z => (normalizedCoinPrefix d a ε (Function.update x p z) j-target)/ε^d)
      (normalizedCoinSensitivity d a ε x p j) (x p) := by
  have h := ((normalized_coin_prefix_derivative hd a ε x hp j).sub_const target).div_const (ε^d)
  convert h using 1
  field_simp

private def mixedSensitivity (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ)
    (p q j : ℕ) : ℝ :=
  triangularSolve (depthCoefficient d a ε x) (fun k =>
    (if k=p then normalizedCoinSensitivity d a ε x q (p-d) else 0)+
    (if k=q then normalizedCoinSensitivity d a ε x p (q-d) else 0)) j

/-- Differentiate the normalized first derivative to obtain the mixed
entry of the Hessian of the endpoint residual. -/
theorem normalized_endpoint_mixed_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p q : ℕ}
    (hq : d<q) (j : ℕ) :
    HasDerivAt (fun z => normalizedCoinSensitivity d a ε (Function.update x q z) p j)
      (ε^d*mixedSensitivity d a ε x p q j) (x q) := by
  let A (z : ℝ) := depthCoefficient d a ε (Function.update x q z)
  let A₀ := depthCoefficient d a ε x
  let b (z : ℝ) (k : ℕ) := if k=p then normalizedCoinPrefix d a ε (Function.update x q z) (p-d) else 0
  let f (k : ℕ) := if k=p then normalizedCoinSensitivity d a ε x q (p-d) else 0
  let Δ (k i : ℕ) := depthCoefficientPartial d ε q k i
  have hc : A (x q)=A₀ := by simp only [A,A₀,Function.update_eq_self]
  have hb (k : ℕ) : HasDerivAt (fun z => b z k) (ε^d*f k) (x q) := by
    by_cases h : k=p
    · simpa only [b,f,if_pos h] using normalized_coin_prefix_derivative hd a ε x hq (p-d)
    · simpa only [b,f,if_neg h,mul_zero] using hasDerivAt_const (x q) (0:ℝ)
  have he (k : ℕ) : triangularSolve (A (x q)) (b (x q)) k =
      normalizedCoinSensitivity d a ε x p k := by
    rw [hc]
    simp only [b,A₀,Function.update_eq_self,normalizedCoinSensitivity]
  have h := triangular_solve_derivative (a := A) (b := b) (da := Δ)
    (fun k i _ => depth_coefficient_partial a ε x hq k i) hb j
  have eq (k : ℕ) :
      ε^d*f k+(∑ i : Fin k, Δ k i*triangularSolve (A (x q)) (b (x q)) i) =
      ε^d*(f k+(if k=q then normalizedCoinSensitivity d a ε x p (q-d) else 0)) := by
    simp_rw [he]
    rw [sum_depth_partial hd hq]
    ring
  simp_rw [eq,triangular_solve_scale,hc] at h
  exact h

/-- The normalized source for the endpoint Hessian stays uniformly
bounded on the same families as the first derivative. -/
theorem normalized_endpoint_mixed_bound {α : Type*} (l : Filter α)
    (d : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : ε =O[l] fun _ => (1:ℝ)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) (p q j : ℕ) :
    (fun z => ε z^d*mixedSensitivity d (a z) (ε z) (x z) p q j) =O[l] (fun z => ε z^d) := by
  let b (z : α) (k : ℕ) :=
    (if k=p then normalizedCoinSensitivity d (a z) (ε z) (x z) q (p-d) else 0)+
    (if k=q then normalizedCoinSensitivity d (a z) (ε z) (x z) p (q-d) else 0)
  let b₀ (k : ℕ) :=
    (if k=p then (if q≤p-d then (1:ℝ) else 0) else 0)+
    (if k=q then (if p≤q-d then (1:ℝ) else 0) else 0)
  have hpart (p q k : ℕ) :
      (fun z => (if k=p then normalizedCoinSensitivity d (a z) (ε z) (x z) q (p-d) else 0)-
        (if k=p then (if q≤p-d then 1 else 0) else 0)) =O[l] ε := by
    by_cases h : k=p
    · simpa only [h,if_true] using
        normalized_coin_sensitivity_error l d ε a x he hε ha hx q (p-d)
    · simpa only [if_neg h,sub_self] using isBigO_zero ε l
  have hb (k : ℕ) : (fun z => b z k-b₀ k) =O[l] ε := by
    convert (hpart p q k).add (hpart q p k) using 1
    funext z
    dsimp only [b,b₀]
    ring
  let c := triangularSolve predecessorCoefficient b₀ j
  have h := triangular_solve_perturbation l ε (fun z => depthCoefficient d (a z) (ε z) (x z))
    b predecessorCoefficient b₀ he (depth_coefficient_error l d ε a x hε ha hx) hb j
  have h' : (fun z => mixedSensitivity d (a z) (ε z) (x z) p q j) =O[l] (fun _ => (1:ℝ)) := by
    convert (h.trans he).add (isBigO_const_const c (one_ne_zero : (1:ℝ) ≠ 0) l) using 1
    funext z
    change _ = mixedSensitivity d (a z) (ε z) (x z) p q j-c+c
    ring
  simpa only [mul_one] using (isBigO_refl (fun z => ε z^d) l).mul h'

/-- The actual mixed partial of the endpoint residual is the derivative
of the normalized sensitivity, with the same bound on its scale. -/
theorem normalized_endpoint_hessian {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) {ε : ℝ} (he : ε ≠ 0) (x : ℕ → ℝ)
    {p q : ℕ} (hp : d<p) (hq : d<q) (j : ℕ) (target : ℝ) :
    HasDerivAt (fun z =>
      deriv (fun w => (normalizedCoinPrefix d a ε
        (Function.update (Function.update x q z) p w) j-target)/ε^d) ((Function.update x q z) p))
      (ε^d*mixedSensitivity d a ε x p q j) (x q) := by
  convert normalized_endpoint_mixed_derivative hd a ε x (p := p) hq j using 1
  funext z
  exact (normalized_endpoint_derivative hd a he (Function.update x q z) hp j target).deriv

/-- The ratio multiplied by the reciprocal scale, so its leading term is one. -/
def normalizedCoinRatio (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  normalizedCoinPrefix d a ε x j / normalizedCoinPrefix d a ε x (j-1)

def normalizedRatioSensitivity (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ)
    (p j : ℕ) :=
  (normalizedCoinSensitivity d a ε x p j*normalizedCoinPrefix d a ε x (j-1)-
    normalizedCoinPrefix d a ε x j*normalizedCoinSensitivity d a ε x p (j-1)) /
      normalizedCoinPrefix d a ε x (j-1)^2

theorem normalized_ratio_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : d<p) (j : ℕ)
    (hne : normalizedCoinPrefix d a ε x (j-1) ≠ 0) :
    HasDerivAt (fun z => normalizedCoinRatio d a ε (Function.update x p z) j)
      (ε^d*normalizedRatioSensitivity d a ε x p j) (x p) := by
  have hh := (normalized_coin_prefix_derivative hd a ε x hp j).div
    (normalized_coin_prefix_derivative hd a ε x hp (j-1)) (by
      simpa only [Function.update_eq_self] using hne)
  convert hh using 1
  simp only [Function.update_eq_self]
  unfold normalizedRatioSensitivity
  ring

/-- The phase mass `A` multiplied by the reciprocal scale. -/
def normalizedPhaseMass (d k : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ico (d+1) (k+1), x j*normalizedCoinRatio d a ε x (j-d)

def phaseMassSensitivity (d k : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p : ℕ) :=
  normalizedCoinRatio d a ε x (p-d)+ε^d*
    ∑ j ∈ Ico (d+1) (k+1), x j*normalizedRatioSensitivity d a ε x p (j-d)

/-- Exact coordinate derivative of the normalized phase mass. -/
theorem normalized_phase_mass_derivative {d k : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : p ∈ Ico (d+1) (k+1))
    (hne : ∀ j ∈ Ico (d+1) (k+1), normalizedCoinPrefix d a ε x (j-d-1) ≠ 0) :
    HasDerivAt (fun z => normalizedPhaseMass d k a ε (Function.update x p z))
      (phaseMassSensitivity d k a ε x p) (x p) := by
  have hp' : d<p := by have := (mem_Ico.mp hp).1; omega
  have h (j : ℕ) (hj : j ∈ Ico (d+1) (k+1)) :
      HasDerivAt (fun z => Function.update x p z j*
        normalizedCoinRatio d a ε (Function.update x p z) (j-d))
        ((if j=p then 1 else 0)*normalizedCoinRatio d a ε x (j-d)+
          x j*(ε^d*normalizedRatioSensitivity d a ε x p (j-d))) (x p) := by
    have hu : HasDerivAt (fun z => Function.update x p z j) (if j=p then 1 else 0) (x p) := by
      by_cases he : j=p
      · subst j
        simpa [Function.update_self,id] using hasDerivAt_id (x p)
      · simpa only [Function.update_of_ne he,if_neg he] using hasDerivAt_const (x p) (x j)
    simpa only [Function.update_eq_self] using
      hu.mul (normalized_ratio_derivative hd a ε x hp' (j-d) (hne j hj))
  convert HasDerivAt.fun_sum h using 1
  unfold phaseMassSensitivity
  rw [sum_add_distrib, mul_sum]
  congr 1
  · simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',hp,if_true]
  · apply sum_congr rfl
    intro j _
    ring

theorem normalized_prefix_tendsto_one {α : Type*} (l : Filter α)
    (d : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) (j : ℕ) :
    Tendsto (fun z => normalizedCoinPrefix d (a z) (ε z) (x z) j) l (nhds 1) := by
  have h := (normalized_coin_prefix_error l d ε a x (he.isBigO_one ℝ) hε ha hx j).trans_tendsto he
  simpa only [zero_add,sub_add_cancel] using h.add (tendsto_const_nhds (x := (1:ℝ)))

/-- The normalized active gradient of `A` is one plus a uniform reciprocal
error, on the same families as the normalized endpoint gradient. -/
theorem normalized_phase_mass_gradient_error {α : Type*} (l : Filter α)
    {d k p : ℕ}
    (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) :
    (fun z => phaseMassSensitivity d k (a z) (ε z) (x z) p-1) =O[l] ε := by
  let s (j : ℕ) (z : α) := normalizedCoinPrefix d (a z) (ε z) (x z) j
  let sens (j : ℕ) (z : α) := normalizedCoinSensitivity d (a z) (ε z) (x z) p j
  have hs (j : ℕ) : Tendsto (s j) l (nhds 1) := normalized_prefix_tendsto_one l d ε a x he hε ha hx j
  have hs' (j : ℕ) : (fun z => s j z-1) =O[l] ε :=
    normalized_coin_prefix_error l d ε a x (he.isBigO_one ℝ) hε ha hx j
  have hS (j : ℕ) : sens j =O[l] (fun _ => (1:ℝ)) := by
    have hh := (normalized_coin_sensitivity_error l d ε a x (he.isBigO_one ℝ) hε ha hx p j).trans (he.isBigO_one ℝ)
    convert hh.add (isBigO_const_const (if p≤j then (1:ℝ) else 0) one_ne_zero l) using 1
    funext z
    ring
  have hinv (j : ℕ) : Tendsto (fun z => (s j z)⁻¹) l (nhds 1) := by
    simpa only [inv_one] using (hs j).inv₀ one_ne_zero
  have hr (j : ℕ) : (fun z => normalizedCoinRatio d (a z) (ε z) (x z) j-1) =O[l] ε := by
    have hh := ((hs' j).sub (hs' (j-1))).mul ((hinv (j-1)).isBigO_one ℝ)
    have hnz := (hs (j-1)).eventually_ne one_ne_zero
    apply (by simpa only [mul_one] using hh : (fun z => ((s j z-1)-(s (j-1) z-1))*(s (j-1) z)⁻¹) =O[l] ε).congr'
      ?_ Filter.EventuallyEq.rfl
    filter_upwards [hnz] with z hz
    unfold normalizedCoinRatio
    change _ = s j z/s (j-1) z-1
    field_simp
    ring
  have hc (j : ℕ) : (fun z => normalizedRatioSensitivity d (a z) (ε z) (x z) p (j-d)) =O[l]
      (fun _ => (1:ℝ)) := by
    let i := j-d
    have hh := ((hS i).mul ((hs (i-1)).isBigO_one ℝ)).sub (((hs i).isBigO_one ℝ).mul (hS (i-1)))
    have hh' := hh.mul (((hinv (i-1)).pow 2).isBigO_one ℝ)
    simpa only [one_mul,mul_one,normalizedRatioSensitivity,div_eq_mul_inv,inv_pow] using hh'
  have hsum : (fun z => ∑ j ∈ Ico (d+1) (k+1),
      x z j*normalizedRatioSensitivity d (a z) (ε z) (x z) p (j-d)) =O[l] (fun _ => (1:ℝ)) :=
    IsBigO.sum fun j _ => by simpa only [one_mul] using (hx j).mul (hc j)
  have he' : (fun z => ε z^d*(∑ j ∈ Ico (d+1) (k+1),
      x z j*normalizedRatioSensitivity d (a z) (ε z) (x z) p (j-d))) =O[l] ε := by
    simpa only [mul_one] using hε.mul hsum
  convert (hr (p-d)).add he' using 1
  funext z
  unfold phaseMassSensitivity
  ring

/-- Derivative of the scaled quotient sensitivity, retaining the small factor
in both prefix derivatives. -/
def ratioSensitivityPartial (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ)
    (p q j : ℕ) :=
  let s := normalizedCoinPrefix d a ε x
  let u := normalizedCoinSensitivity d a ε x p
  let v := fun i => ε^d*normalizedCoinSensitivity d a ε x q i
  let w := fun i => ε^d*mixedSensitivity d a ε x p q i
  let i := j-1
  ((w j*s i+u j*v i-(v j*u i+s j*w i))*s i^2-
    (u j*s i-s j*u i)*(v i*s i+s i*v i))/(s i^2)^2

theorem ratio_sensitivity_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p : ℕ) {q : ℕ} (hq : d<q) (j : ℕ)
    (hne : normalizedCoinPrefix d a ε x (j-1) ≠ 0) :
    HasDerivAt (fun z => normalizedRatioSensitivity d a ε (Function.update x q z) p j)
      (ratioSensitivityPartial d a ε x p q j) (x q) := by
  have s := normalized_coin_prefix_derivative hd a ε x hq
  have u := normalized_endpoint_mixed_derivative hd a ε x (p := p) hq
  have h := (((u j).mul (s (j-1))).sub ((s j).mul (u (j-1)))).div
    ((s (j-1)).mul (s (j-1))) (by simp [hne])
  simpa only [normalizedRatioSensitivity,ratioSensitivityPartial,Function.update_eq_self,
    Pi.mul_apply,Pi.sub_apply,pow_two] using h

def phaseMassPartial (d k : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p q : ℕ) :=
  ε^d*(normalizedRatioSensitivity d a ε x q (p-d)+
    ∑ j ∈ Ico (d+1) (k+1),
      ((if j=q then 1 else 0)*normalizedRatioSensitivity d a ε x p (j-d)+
        x j*ratioSensitivityPartial d a ε x p q (j-d)))

theorem normalized_phase_mass_hessian {d k : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p q : ℕ} (hp : p ∈ Ico (d+1) (k+1))
    (hq : d<q)
    (hne : ∀ j ∈ Ico (d+1) (k+1), normalizedCoinPrefix d a ε x (j-d-1) ≠ 0) :
    HasDerivAt (fun z => phaseMassSensitivity d k a ε (Function.update x q z) p)
      (phaseMassPartial d k a ε x p q) (x q) := by
  have h (j : ℕ) (hj : j ∈ Ico (d+1) (k+1)) :
      HasDerivAt (fun z => Function.update x q z j*
        normalizedRatioSensitivity d a ε (Function.update x q z) p (j-d))
        ((if j=q then 1 else 0)*normalizedRatioSensitivity d a ε x p (j-d)+
          x j*ratioSensitivityPartial d a ε x p q (j-d)) (x q) := by
    have hu : HasDerivAt (fun z => Function.update x q z j) (if j=q then 1 else 0) (x q) := by
      by_cases he : j=q
      · subst j
        simpa [Function.update_self,id] using hasDerivAt_id (x q)
      · simpa only [Function.update_of_ne he,if_neg he] using hasDerivAt_const (x q) (x j)
    simpa only [Function.update_eq_self] using
      hu.mul (ratio_sensitivity_derivative hd a ε x p hq (j-d) (hne j hj))
  simpa only [phaseMassSensitivity,phaseMassPartial,mul_add] using
    (normalized_ratio_derivative hd a ε x hq (p-d) (hne p hp)).add
      ((HasDerivAt.fun_sum h).const_mul (ε^d))

theorem normalized_phase_mass_hessian_bound {α : Type*} (l : Filter α)
    (d k p q : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) :
    (fun z => phaseMassPartial d k (a z) (ε z) (x z) p q) =O[l] (fun z => ε z^d) := by
  let s (j : ℕ) (z : α) := normalizedCoinPrefix d (a z) (ε z) (x z) j
  let u (r j : ℕ) (z : α) := normalizedCoinSensitivity d (a z) (ε z) (x z) r j
  let v (j : ℕ) (z : α) := ε z^d*u q j z
  let w (j : ℕ) (z : α) := ε z^d*mixedSensitivity d (a z) (ε z) (x z) p q j
  have hs (j : ℕ) : Tendsto (s j) l (nhds 1) := normalized_prefix_tendsto_one l d ε a x he hε ha hx j
  have hu (r j : ℕ) : Tendsto (u r j) l (nhds (if r≤j then 1 else 0)) := by
    have h := (normalized_coin_sensitivity_error l d ε a x (he.isBigO_one ℝ) hε ha hx r j).trans_tendsto he
    simpa only [zero_add,sub_add_cancel] using h.add
      (tendsto_const_nhds (x := (if r≤j then (1:ℝ) else 0)))
  have hv (j : ℕ) : Tendsto (v j) l (nhds 0) := by
    simpa only [zero_mul] using (hε.trans_tendsto he).mul (hu q j)
  have hw (j : ℕ) : Tendsto (w j) l (nhds 0) :=
    (normalized_endpoint_mixed_bound l d ε a x (he.isBigO_one ℝ) hε ha hx p q j).trans_tendsto
      (hε.trans_tendsto he)
  have hr (r j : ℕ) : (fun z => normalizedRatioSensitivity d (a z) (ε z) (x z) r j) =O[l]
      (fun _ => (1:ℝ)) :=
    ((((hu r j).mul (hs (j-1))).sub ((hs j).mul (hu r (j-1)))).div
      ((hs (j-1)).pow 2) (by norm_num)).isBigO_one ℝ
  have ht (j : ℕ) : (fun z => ratioSensitivityPartial d (a z) (ε z) (x z) p q j) =O[l]
      (fun _ => (1:ℝ)) := by
    let i := j-1
    have h₁ := (((hw j).mul (hs i)).add ((hu p j).mul (hv i))).sub
      (((hv j).mul (hu p i)).add ((hs j).mul (hw i)))
    have h₂ := ((hu p j).mul (hs i)).sub ((hs j).mul (hu p i))
    have h₃ := ((hv i).mul (hs i)).add ((hs i).mul (hv i))
    exact (((h₁.mul ((hs i).pow 2)).sub (h₂.mul h₃)).div
      (((hs i).pow 2).pow 2) (by norm_num)).isBigO_one ℝ
  have hsum : (fun z => ∑ j ∈ Ico (d+1) (k+1),
      ((if j=q then 1 else 0)*normalizedRatioSensitivity d (a z) (ε z) (x z) p (j-d)+
        x z j*ratioSensitivityPartial d (a z) (ε z) (x z) p q (j-d))) =O[l] (fun _ => (1:ℝ)) := by
    apply IsBigO.sum
    intro j _
    simpa only [one_mul] using ((hr p (j-d)).const_mul_left (if j=q then (1:ℝ) else 0)).add
      (by simpa only [one_mul] using (hx j).mul (ht (j-d)))
  simpa only [mul_one,phaseMassPartial] using
    (isBigO_refl (fun z => ε z^d) l).mul ((hr q (p-d)).add hsum)

/-- β = s_i/s_j for an arbitrary retained lag j-i. -/
def prefixWeight (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (i j : ℕ) :=
  normalizedCoinPrefix d a ε x i / normalizedCoinPrefix d a ε x j

def weightPartial (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p i j : ℕ) :=
  let s := normalizedCoinPrefix d a ε x
  let u := normalizedCoinSensitivity d a ε x p
  (u i*s j-s i*u j)/(s j)^2

def weightMixed (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p q i j : ℕ) :=
  let s := normalizedCoinPrefix d a ε x
  let u := normalizedCoinSensitivity d a ε x p
  let v := fun r => ε^d*normalizedCoinSensitivity d a ε x q r
  let w := fun r => ε^d*mixedSensitivity d a ε x p q r
  ((w i*s j+u i*v j-(v i*u j+s i*w j))*s j^2-
    (u i*s j-s i*u j)*(v j*s j+s j*v j))/(s j^2)^2

theorem prefix_weight_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : d<p) (i j : ℕ)
    (hne : normalizedCoinPrefix d a ε x j ≠ 0) :
    HasDerivAt (fun z => prefixWeight d a ε (Function.update x p z) i j)
      (ε^d*weightPartial d a ε x p i j) (x p) := by
  have s := normalized_coin_prefix_derivative hd a ε x hp
  convert (s i).div (s j) (by simpa only [Function.update_eq_self] using hne) using 1
  simp only [Function.update_eq_self,weightPartial]
  ring

theorem weight_partial_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p : ℕ) {q : ℕ} (hq : d<q) (i j : ℕ)
    (hne : normalizedCoinPrefix d a ε x j ≠ 0) :
    HasDerivAt (fun z => weightPartial d a ε (Function.update x q z) p i j)
      (weightMixed d a ε x p q i j) (x q) := by
  have s := normalized_coin_prefix_derivative hd a ε x hq
  have u := normalized_endpoint_mixed_derivative hd a ε x (p := p) hq
  have h := (((u i).mul (s j)).sub ((s i).mul (u j))).div
    ((s j).mul (s j)) (by simp [hne])
  simpa only [weightPartial,weightMixed,Function.update_eq_self,
    Pi.mul_apply,Pi.sub_apply,pow_two] using h

/-- α = β (ρ_i - 1)/T. -/
def quadraticWeight (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (i j : ℕ) :=
  prefixWeight d a ε x i j * (prefixWeight d a ε x i (i-1)-ε)

def quadraticWeightPartial (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p i j : ℕ) :=
  weightPartial d a ε x p i j * (prefixWeight d a ε x i (i-1)-ε)+
    prefixWeight d a ε x i j * weightPartial d a ε x p i (i-1)

theorem quadratic_weight_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : d<p) (i j : ℕ)
    (hj : normalizedCoinPrefix d a ε x j ≠ 0)
    (hi : normalizedCoinPrefix d a ε x (i-1) ≠ 0) :
    HasDerivAt (fun z => quadraticWeight d a ε (Function.update x p z) i j)
      (ε^d*quadraticWeightPartial d a ε x p i j) (x p) := by
  have f := prefix_weight_derivative hd a ε x hp i
  convert (f j hj).mul ((f (i-1) hi).sub_const ε) using 1
  simp only [Function.update_eq_self,quadraticWeightPartial]
  ring

theorem prefix_weight_estimates {α : Type*} (l : Filter α)
    (d p q i j : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) :
    (fun z => prefixWeight d (a z) (ε z) (x z) i j-1) =O[l] ε ∧
    (fun z => weightPartial d (a z) (ε z) (x z) p i j) =O[l] (fun _ => (1:ℝ)) ∧
    (fun z => weightMixed d (a z) (ε z) (x z) p q i j) =O[l] (fun _ => (1:ℝ)) := by
  let s (j : ℕ) (z : α) := normalizedCoinPrefix d (a z) (ε z) (x z) j
  let u (r j : ℕ) (z : α) := normalizedCoinSensitivity d (a z) (ε z) (x z) r j
  let v (j : ℕ) (z : α) := ε z^d*u q j z
  let w (j : ℕ) (z : α) := ε z^d*mixedSensitivity d (a z) (ε z) (x z) p q j
  have hs (j : ℕ) : Tendsto (s j) l (nhds 1) := normalized_prefix_tendsto_one l d ε a x he hε ha hx j
  have hu (r j : ℕ) : Tendsto (u r j) l (nhds (if r≤j then 1 else 0)) := by
    have h := (normalized_coin_sensitivity_error l d ε a x (he.isBigO_one ℝ) hε ha hx r j).trans_tendsto he
    simpa only [zero_add,sub_add_cancel] using h.add
      (tendsto_const_nhds (x := (if r≤j then (1:ℝ) else 0)))
  have hv (j : ℕ) : Tendsto (v j) l (nhds 0) := by
    simpa only [zero_mul] using (hε.trans_tendsto he).mul (hu q j)
  have hw (j : ℕ) : Tendsto (w j) l (nhds 0) :=
    (normalized_endpoint_mixed_bound l d ε a x (he.isBigO_one ℝ) hε ha hx p q j).trans_tendsto
      (hε.trans_tendsto he)
  have hs' (r : ℕ) : (fun z => s r z-1) =O[l] ε :=
    normalized_coin_prefix_error l d ε a x (he.isBigO_one ℝ) hε ha hx r
  refine ⟨?_,?_,?_⟩
  · have hh := ((hs' i).sub (hs' j)).mul (((hs j).inv₀ one_ne_zero).isBigO_one ℝ)
    simp only [mul_one] at hh
    apply hh.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [(hs j).eventually_ne one_ne_zero] with z hz
    change _ = s i z/s j z-1
    field_simp
    ring
  · exact ((((hu p i).mul (hs j)).sub ((hs i).mul (hu p j))).div
      ((hs j).pow 2) (by norm_num)).isBigO_one ℝ
  · have h₁ := (((hw i).mul (hs j)).add ((hu p i).mul (hv j))).sub
      (((hv i).mul (hu p j)).add ((hs i).mul (hw j)))
    have h₂ := ((hu p i).mul (hs j)).sub ((hs i).mul (hu p j))
    have h₃ := ((hv j).mul (hs j)).add ((hs j).mul (hv j))
    exact (((h₁.mul ((hs j).pow 2)).sub (h₂.mul h₃)).div
      (((hs j).pow 2).pow 2) (by norm_num)).isBigO_one ℝ

def quadraticWeightMixed (d : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p q i j : ℕ) :=
  let b := prefixWeight d a ε x i
  let u := weightPartial d a ε x p i
  let v := fun r => ε^d*weightPartial d a ε x q i r
  let w := weightMixed d a ε x p q i
  (w j*(b (i-1)-ε)+u j*v (i-1))+(v j*u (i-1)+b j*w (i-1))

theorem quadratic_weight_mixed_derivative {d : ℕ} (hd : 0 < d)
    (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (p : ℕ) {q : ℕ} (hq : d<q) (i j : ℕ)
    (hj : normalizedCoinPrefix d a ε x j ≠ 0)
    (hi : normalizedCoinPrefix d a ε x (i-1) ≠ 0) :
    HasDerivAt (fun z => quadraticWeightPartial d a ε (Function.update x q z) p i j)
      (quadraticWeightMixed d a ε x p q i j) (x q) := by
  have f := prefix_weight_derivative hd a ε x hq i
  have g := weight_partial_derivative hd a ε x p hq i
  simpa only [quadraticWeightPartial,quadraticWeightMixed,Function.update_eq_self] using
    ((g j hj).mul ((f (i-1) hi).sub_const ε)).add ((f j hj).mul (g (i-1) hi))

theorem quadratic_weight_estimates {α : Type*} (l : Filter α)
    (d p q i j : ℕ) (ε : α → ℝ) (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hε : (fun z => ε z ^ d) =O[l] ε)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ)) :
    (fun z => quadraticWeight d (a z) (ε z) (x z) i j-1) =O[l] ε ∧
    (fun z => quadraticWeightPartial d (a z) (ε z) (x z) p i j) =O[l] (fun _ => (1:ℝ)) ∧
    (fun z => quadraticWeightMixed d (a z) (ε z) (x z) p q i j) =O[l] (fun _ => (1:ℝ)) := by
  have H (r k : ℕ) := prefix_weight_estimates l d r q i k ε a x he hε ha hx
  have B (k : ℕ) : (fun z => prefixWeight d (a z) (ε z) (x z) i k) =O[l] fun _ => (1:ℝ) := by
    simpa only [sub_add_cancel] using (((H p k).1.trans (he.isBigO_one ℝ)).add
      (isBigO_const_const (1:ℝ) one_ne_zero l))
  have V (k : ℕ) : (fun z => ε z^d*weightPartial d (a z) (ε z) (x z) q i k)
      =O[l] fun _ => (1:ℝ) := by
    simpa only [one_mul] using (hε.trans (he.isBigO_one ℝ)).mul (H q k).2.1
  have A := (B (i-1)).sub (he.isBigO_one ℝ)
  refine ⟨?_,?_,?_⟩
  · have h := (H p j).1.mul A
    simp only [mul_one] at h
    convert h.add ((H p (i-1)).1.sub (isBigO_refl ε l)) using 1
    funext z
    unfold quadraticWeight
    ring
  · simpa only [mul_one,quadraticWeightPartial] using
      ((H p j).2.1.mul A).add ((B j).mul (H p (i-1)).2.1)
  · simpa only [mul_one,quadraticWeightMixed] using
      (((H p j).2.2.mul A).add ((H p j).2.1.mul (V (i-1)))).add
        (((V j).mul (H p (i-1)).2.1).add ((B j).mul (H p (i-1)).2.2))

end Coins
