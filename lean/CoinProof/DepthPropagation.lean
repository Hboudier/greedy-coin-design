import CoinProof.DepthQuadratic

noncomputable section
namespace Coins
open Asymptotics Filter Finset

/-- The normalized sensitivities of the recursive E terms. M is the
strictly lower triangular coefficient matrix. U and g are its derivative
and the derivative of the direct terms, both divided by ε^(d-1). -/
def correctionPartial (M U : ℕ → ℕ → ℝ) (b g : ℕ → ℝ) :=
  triangularSolve M (fun j => g j + ∑ i : Fin j, U j i * triangularSolve M b i)

private theorem solve_scale (M : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (e : ℝ) (j : ℕ) :
    triangularSolve M (fun i => e*b i) j = e*triangularSolve M b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [triangularSolve,triangularSolve.eq_1 M b j,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [ih i i.isLt]
    ring

theorem correction_partial_derivative {M : ℝ → ℕ → ℕ → ℝ} {b : ℝ → ℕ → ℝ}
    {U : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {x e : ℝ}
    (hM : ∀ j i, i < j → HasDerivAt (fun z => M z j i) (e*U j i) x)
    (hb : ∀ j, HasDerivAt (fun z => b z j) (e*g j) x) (j : ℕ) :
    HasDerivAt (fun z => triangularSolve (M z) (b z) j)
      (e*correctionPartial (M x) U (b x) g j) x := by
  unfold correctionPartial
  rw [← solve_scale]
  simpa only [mul_add,mul_sum,mul_assoc] using
    (triangular_solve_derivative (a := M) (b := b) (da := fun j i => e*U j i)
      (db := fun j => e*g j) hM hb j)

variable {α : Type*} (l : Filter α) (ε : α → ℝ) (M : α → ℕ → ℕ → ℝ)
    (b : α → ℕ → ℝ) (he : ε =O[l] fun _ => (1:ℝ))
    (hm : ∀ j i, i<j → (fun z => M z j i) =O[l] ε)
    (hb : ∀ j, (fun z => b z j) =O[l] fun _ => (1:ℝ))

include he hm hb in
theorem small_triangular_bound (j : ℕ) :
    (fun z => triangularSolve (M z) (b z) j) =O[l] fun _ => (1:ℝ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hs : (fun z => ∑ i : Fin j, M z j i * triangularSolve (M z) (b z) i)
        =O[l] (fun _ => (1:ℝ)) := by
      apply IsBigO.sum
      intro i _
      simpa only [one_mul] using ((hm j i i.isLt).trans he).mul (ih i i.isLt)
    convert (hb j).add hs using 1
    funext z
    rw [triangularSolve]

include he hm hb in
theorem correction_partial_error (U : α → ℕ → ℕ → ℝ) (g : α → ℕ → ℝ)
    (hu : ∀ j i, i<j → (fun z => U z j i) =O[l] ε)
    (hg : ∀ j, (fun z => g z j) =O[l] fun _ => (1:ℝ)) (j : ℕ) :
    (fun z => correctionPartial (M z) (U z) (b z) (g z) j-g z j) =O[l] ε := by
  let c (z : α) (j : ℕ) := g z j+∑ i : Fin j, U z j i*triangularSolve (M z) (b z) i
  have hs (j : ℕ) : (fun z => ∑ i : Fin j, U z j i*triangularSolve (M z) (b z) i) =O[l] ε := by
    apply IsBigO.sum
    intro i _
    simpa only [mul_one] using (hu j i i.isLt).mul (small_triangular_bound l ε M b he hm hb i)
  have hc (j : ℕ) : (fun z => c z j) =O[l] fun _ => (1:ℝ) := (hg j).add ((hs j).trans he)
  have ht : (fun z => ∑ i : Fin j, M z j i*triangularSolve (M z) (c z) i) =O[l] ε := by
    apply IsBigO.sum
    intro i _
    simpa only [mul_one] using (hm j i i.isLt).mul (small_triangular_bound l ε M c he hm hc i)
  convert (hs j).add ht using 1
  funext z
  change triangularSolve (M z) (c z) j-g z j = _
  rw [triangularSolve]
  unfold c
  ring

def partialSource (M U : ℕ → ℕ → ℝ) (b g : ℕ → ℝ) (j : ℕ) :=
  g j+∑ i : Fin j, U j i*triangularSolve M b i

def mixedSource (M U W : ℕ → ℕ → ℝ) (b h y : ℕ → ℝ) (j : ℕ) :=
  h j+∑ i : Fin j, (W j i*triangularSolve M b i+U j i*y i)

def correctionMixed (M U V W : ℕ → ℕ → ℝ) (b g h y : ℕ → ℝ) :=
  correctionPartial M V (partialSource M U b g) (mixedSource M U W b h y)

theorem correction_mixed_derivative {M U : ℝ → ℕ → ℕ → ℝ} {b g : ℝ → ℕ → ℝ}
    {V W : ℕ → ℕ → ℝ} {h y : ℕ → ℝ} {x : ℝ}
    (hM : ∀ j i, i < j → HasDerivAt (fun z => M z j i) (V j i) x)
    (hU : ∀ j i, i < j → HasDerivAt (fun z => U z j i) (W j i) x)
    (hy : ∀ j, HasDerivAt (fun z => triangularSolve (M z) (b z) j) (y j) x)
    (hg : ∀ j, HasDerivAt (fun z => g z j) (h j) x) (j : ℕ) :
    HasDerivAt (fun z => correctionPartial (M z) (U z) (b z) (g z) j)
      (correctionMixed (M x) (U x) V W (b x) (g x) h y j) x := by
  have hc (k : ℕ) : HasDerivAt (fun z => partialSource (M z) (U z) (b z) (g z) k)
      (mixedSource (M x) (U x) W (b x) h y k) x := by
    have hh (i : Fin k) : HasDerivAt
        (fun z => U z k i * triangularSolve (M z) (b z) i)
        (W k i * triangularSolve (M x) (b x) i + U x k i*y i) x :=
      (hU k i i.isLt).mul (hy i)
    exact (hg k).add (HasDerivAt.fun_sum (u := (univ : Finset (Fin k))) (fun i _ => hh i))
  exact triangular_solve_derivative (a := M)
    (b := fun z => partialSource (M z) (U z) (b z) (g z)) hM hc j

include he hm hb in
theorem correction_mixed_error (U V W : α → ℕ → ℕ → ℝ) (g h y : α → ℕ → ℝ)
    (hu : ∀ j i, i<j → (fun z => U z j i) =O[l] ε)
    (hv : ∀ j i, i<j → (fun z => V z j i) =O[l] ε)
    (hw : ∀ j i, i<j → (fun z => W z j i) =O[l] ε)
    (hg : ∀ j, (fun z => g z j) =O[l] fun _ => (1:ℝ))
    (hh : ∀ j, (fun z => h z j) =O[l] fun _ => (1:ℝ))
    (hy : ∀ j, (fun z => y z j) =O[l] fun _ => (1:ℝ)) (j : ℕ) :
    (fun z => correctionMixed (M z) (U z) (V z) (W z) (b z) (g z) (h z) (y z) j-h z j)
      =O[l] ε := by
  let c (z : α) := partialSource (M z) (U z) (b z) (g z)
  let f (z : α) := mixedSource (M z) (U z) (W z) (b z) (h z) (y z)
  have hc (k : ℕ) : (fun z => c z k) =O[l] fun _ => (1:ℝ) := by
    have hs : (fun z => ∑ i : Fin k, U z k i*triangularSolve (M z) (b z) i) =O[l] ε := by
      apply IsBigO.sum
      intro i _
      simpa only [mul_one] using (hu k i i.isLt).mul (small_triangular_bound l ε M b he hm hb i)
    exact (hg k).add (hs.trans he)
  have hs (k : ℕ) : (fun z => ∑ i : Fin k,
      (W z k i*triangularSolve (M z) (b z) i+U z k i*y z i)) =O[l] ε := by
    apply IsBigO.sum
    intro i _
    simpa only [mul_one] using ((hw k i i.isLt).mul
      (small_triangular_bound l ε M b he hm hb i)).add ((hu k i i.isLt).mul (hy i))
  have hf (k : ℕ) : (fun z => f z k) =O[l] fun _ => (1:ℝ) := (hh k).add ((hs k).trans he)
  convert (correction_partial_error l ε M c he hm hc V f hv hf j).add (hs j) using 1
  funext z
  change correctionPartial (M z) (V z) (c z) (f z) j-h z j = _
  unfold f mixedSource
  ring


/-- The coefficient of E_(j-l) in column j, and its scaled derivative.
The derivative of β is ε^d times v. The fraction derivative is ε^(d-l) times u. -/
def lowerMultiplier (ε : ℝ) (lag : ℕ) (β h : ℝ) := -(ε^lag)*β*h

def lowerPartial (ε : ℝ) (lag : ℕ) (β h u v : ℝ) :=
  -ε*(ε^lag*v*h+β*u)

def lowerMixed (ε : ℝ) (lag : ℕ) (β h u v db dh du dv : ℝ) :=
  -ε*(ε^lag*(dv*h+v*dh)+db*u+β*du)

theorem lower_multiplier_derivative {lag d : ℕ} (hl : 1 ≤ lag) (hd : lag ≤ d)
    {β h : ℝ → ℝ} {ε u v z : ℝ}
    (hb : HasDerivAt β (ε^d*v) z) (hh : HasDerivAt h (ε^(d-lag)*u) z) :
    HasDerivAt (fun w => lowerMultiplier ε lag (β w) (h w))
      (ε^(d-1)*lowerPartial ε lag (β z) (h z) u v) z := by
  convert (hb.mul hh).const_mul (-(ε^lag)) using 1
  · funext w
    simp only [lowerMultiplier,Pi.mul_apply]
    ring
  · unfold lowerPartial
    have e₁ : ε^(d-1)*ε=ε^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have e₂ : ε^lag*ε^(d-lag)=ε^d := by rw [← pow_add,Nat.add_sub_of_le hd]
    linear_combination -(ε^lag*v*h z+β z*u)*e₁ + β z*u*e₂

theorem lower_partial_derivative {β h u v : ℝ → ℝ} {db dh du dv z : ℝ}
    (ε : ℝ) (lag : ℕ) (hb : HasDerivAt β db z) (hh : HasDerivAt h dh z)
    (hu : HasDerivAt u du z) (hv : HasDerivAt v dv z) :
    HasDerivAt (fun w => lowerPartial ε lag (β w) (h w) (u w) (v w))
      (lowerMixed ε lag (β z) (h z) (u z) (v z) db dh du dv) z := by
  have hc := (((hv.const_mul (ε^lag)).mul hh).add (hb.mul hu)).const_mul (-ε)
  convert hc using 1
  simp only [lowerMixed]
  ring

include he in
theorem lower_multiplier_errors (lag : ℕ) (hp : (fun z => ε z^lag) =O[l] ε)
    (β h u v db dh du dv : α → ℝ)
    (hβ : β =O[l] fun _ => (1:ℝ)) (hh : h =O[l] fun _ => (1:ℝ))
    (hu : u =O[l] fun _ => (1:ℝ)) (hv : v =O[l] fun _ => (1:ℝ))
    (hb' : db =O[l] fun _ => (1:ℝ)) (hh' : dh =O[l] fun _ => (1:ℝ))
    (hu' : du =O[l] fun _ => (1:ℝ)) (hv' : dv =O[l] fun _ => (1:ℝ)) :
    (fun z => lowerMultiplier (ε z) lag (β z) (h z)) =O[l] ε ∧
    (fun z => lowerPartial (ε z) lag (β z) (h z) (u z) (v z)) =O[l] ε ∧
    (fun z => lowerMixed (ε z) lag (β z) (h z) (u z) (v z)
      (db z) (dh z) (du z) (dv z)) =O[l] ε := by
  have h₁ := (hp.neg_left.mul hβ).mul hh
  have h₂ := ((hp.trans he).mul hv).mul hh
  have h₃ := hβ.mul hu
  have h₄ := (hv'.mul hh).add (hv.mul hh')
  have h₅ := hb'.mul hu
  have h₆ := hβ.mul hu'
  simp only [mul_one] at h₁ h₂ h₃ h₄ h₅ h₆
  have h₇ := (hp.trans he).mul h₄
  simp only [one_mul] at h₇
  have hr := (isBigO_refl ε l).neg_left
  exact ⟨h₁,by simpa only [mul_one] using hr.mul (h₂.add h₃),
    by simpa only [mul_one] using hr.mul ((h₇.add h₅).add h₆)⟩

end Coins
