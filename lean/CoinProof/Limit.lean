import CoinProof.Uniform
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

open Filter

namespace Coins

theorem leading_limit (N k : ℕ → ℕ) (t : ℕ → ℝ) (cs : ℕ → List ℕ)
    (hk : ∀ i, 1 ≤ k i) (hn : ∀ i, k i ≤ N i) (ht : ∀ i, 1 ≤ t i)
    (root : ∀ i, t i ^ k i = N i) (opt : ∀ i, Optimal (N i) (k i) (cs i))
    (growth : Tendsto t atTop atTop) :
    Tendsto (fun i => mean (cs i) (N i) / ((k i : ℝ) * t i / 2)) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [growth.eventually (eventually_gt_atTop (2/ε))] with i hi
  rw [Real.dist_eq]
  have hp : 0 < t i := lt_of_lt_of_le zero_lt_one (ht i)
  apply lt_of_le_of_lt (relative_error (hk i) (hn i) (ht i) (root i) (opt i))
  rw [div_lt_iff₀ hp, mul_comm]
  exact (div_lt_iff₀ he).mp hi

end Coins
