import CoinProof.Signed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Coins

theorem power_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (((k : ℝ)+1)*x-k*y)*y^k ≤ x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ y, pow_succ x (k+1)]
    have h := mul_le_mul_of_nonneg_right ih hx
    have e := mul_nonneg (mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity)
      (pow_nonneg hy k)) (sq_nonneg (x-y))
    linarith only [h,e]

theorem allocate (k : ℕ) (hk : 0 < (k : ℝ)) (x s : ℝ) (hx : 0 ≤ x) :
    ∃ y : ℝ, 0 ≤ y ∧ ((k : ℝ)+1)*x ≤ s+k*y ∧ s*y^k ≤ x^(k+1) := by
  by_cases h : s ≤ ((k : ℝ)+1)*x
  · let y := (((k : ℝ)+1)*x-s)/k
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) hk.le
    have he : (k : ℝ)*y = ((k : ℝ)+1)*x-s := by unfold y; field_simp
    refine ⟨y,hy,by linarith,?_⟩
    have p := power_tangent x y hx hy k
    rwa [show ((k : ℝ)+1)*x-k*y = s by linarith] at p
  · have hn : k ≠ 0 := by intro e; subst k; simp at hk
    refine ⟨0,le_rfl,by linarith,?_⟩
    rw [zero_pow hn, mul_zero]
    exact pow_nonneg hx _

/-- A supporting line valid at every prefix length, even below the largest coin. -/
theorem prefix_lower (cs : List ℕ) (L : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    let k : ℕ := cs.length+1
    ((k : ℝ)+1)*x*L ≤ 2*(total cs L : ℝ)+(2*(k : ℝ)-1)*L+x^(k+1) := by
  induction cs generalizing L x with
  | nil =>
    simp only [List.length_nil, zero_add, Nat.cast_one, unit_total]
    norm_num
    linarith [tri_real L, sq_nonneg (x-L)]
  | cons a cs ih =>
    let k := cs.length+1
    let q := L / a
    let r := L % a
    have hk : 0 < (k : ℝ) := by unfold k; positivity
    obtain ⟨y,hy,hs,hp⟩ := allocate (k+1) (by positivity) x ((q : ℝ)+1) hx
    have h₁ := ih a y hy
    have h₂ := ih r y hy
    change ((k : ℝ)+1)*y*a ≤ 2*(total cs a : ℝ)+(2*(k : ℝ)-1)*a+y^(k+1) at h₁
    change ((k : ℝ)+1)*y*r ≤ 2*(total cs r : ℝ)+(2*(k : ℝ)-1)*r+y^(k+1) at h₂
    have hn : (L : ℝ) = (a : ℝ)*q+r := by exact_mod_cast (Nat.div_add_mod L a).symm
    have hb : total (a::cs) L = a*tri q + q*r + q*total cs a + total cs r := by
      by_cases ha : 0 < a
      · exact blocks cs a L ha
      · have hz : a = 0 := by omega
        subst a
        simp [q,r,← cost_eq,cost]
    change (((↑(k+1) : ℝ)+1)*x*L) ≤ 2*(total (a::cs) L : ℝ) +
      (2*(↑(k+1) : ℝ)-1)*L+x^(k+1+1)
    have h₃ := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ L by positivity)
    rw [hb]
    push_cast at h₃ ⊢
    rw [hn] at h₃ ⊢
    have ht := congrArg (fun z : ℝ => (a : ℝ)*z) (tri_real q)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (q : ℝ) by positivity)
    have h₅ : 0 ≤ ((q : ℝ)+1)*r := by positivity
    linarith only [h₂,h₃,h₄,h₅,hp,ht]

theorem uniform_lower (cs : List ℕ) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (root : t^(cs.length+1) = N) :
    let k : ℝ := cs.length+1
    (k*t-2*k+1)*N ≤ 2*(total cs N : ℝ) := by
  have h := prefix_lower cs N t ht
  dsimp only at h ⊢
  rw [pow_succ t (cs.length+1),root] at h
  push_cast at h
  linarith

end Coins
