import CoinProof.Audit
import CoinProof.Limit

open Filter
namespace Coins

theorem rounding_of_distance {a : ℤ} {z : ℝ} (h : |(a:ℝ)-z| < 1) :
    a = ⌊z⌋ ∨ a = ⌈z⌉ := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  by_cases ha : (a:ℝ) ≤ z
  · exact Or.inl (Int.floor_eq_iff.mpr ⟨ha,by linarith⟩).symm
  · exact Or.inr (Int.ceil_eq_iff.mpr ⟨by linarith,by linarith⟩).symm

/-- A common error tending to zero gives one threshold for every row and
all ties. The hypothesis only needs exchanges between distinct positions. -/
theorem eventual_row_rounding {n : ℕ} (s : ℝ) (hs : 1 ≤ s) (size : (n:ℝ) = s+2)
    (err : ℕ → ℝ) (lim : Tendsto err atTop (nhds 0)) :
    ∀ᶠ N in atTop, ∀ (a : Fin n → ℤ) (z : Fin n → ℝ),
      (∑ i, (a i:ℝ)) = ∑ i, z i →
      (∀ i j, i ≠ j → (a i:ℝ)-z i-((a j:ℝ)-z j) ≤ 1+1/(8*s)+err N) →
      ∀ i, a i = ⌊z i⌋ ∨ a i = ⌈z i⌉ := by
  have hp : 0 < s := by linarith
  have hd : 0 < 8*s*(s+1) := by positivity
  have he : 0 < (7*s-1)/(8*s*(s+1)) := div_pos (by linarith) hd
  filter_upwards [Metric.tendsto_nhds.mp lim _ he] with N hN
  rw [Real.dist_eq,sub_zero] at hN
  intro a z sum ex i
  let x := fun j => (a j:ℝ)-z j
  have zero : ∑ j, x j = 0 := by
    simp only [x,Finset.sum_sub_distrib,sum,sub_self]
  have small := (lt_div_iff₀ hd).mp hN
  apply rounding_of_distance
  refine transfer_rounding x s (|err N|) hs size zero (by linarith) ?_ i
  intro j k
  rw [lattice_transfer_energy]
  by_cases h : j = k
  · subst k
    linarith [abs_nonneg (err N),show 0 ≤ 1/(8*s) by positivity]
  · unfold x
    linarith only [ex j k h,le_abs_self (err N)]

end Coins
