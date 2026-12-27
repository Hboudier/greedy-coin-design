import CoinProof.Existence
import CoinProof.Lower
import CoinProof.Upper
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean

namespace Coins

/-- Uniform in both parameters. Here t is the positive kth root of N. -/
theorem uniform_optimum {N k : ℕ} {cs : List ℕ} {t : ℝ} (hk : 1 ≤ k)
    (hn : k ≤ N) (ht : 1 ≤ t) (root : t^k = N) (opt : Optimal N k cs) :
    ((k : ℝ)*t-2*k+1)/2 ≤ mean cs N ∧ mean cs N ≤ (k : ℝ)*t/2 := by
  obtain ⟨_,hlen,hmin⟩ := opt
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht' : 0 ≤ t := by linarith
  constructor
  · have h := uniform_lower cs N t ht' (by rw [hlen,root])
    have e : (cs.length : ℝ)+1 = k := by exact_mod_cast hlen
    dsimp only at h
    rw [e] at h
    unfold mean
    rw [le_div_iff₀ hn']
    linarith
  · let b := ⌊t⌋₊+1
    have hb : 2 ≤ b := by
      have h : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
      unfold b
      omega
    have hb' : (b : ℝ)-1 ≤ t := by
      unfold b
      push_cast
      linarith [Nat.floor_le ht']
    have hpow : N ≤ b^k := by
      have h : t ≤ (b : ℝ) := by
        unfold b
        push_cast
        exact (Nat.lt_floor_add_one t).le
      have hp := pow_le_pow_left₀ ht' h k
      rw [root] at hp
      exact_mod_cast hp
    obtain ⟨ds,hv,hl,hu⟩ := geometric b hb (k-1) N (by omega)
    rw [Nat.sub_add_cancel hk] at hu
    have e : (↑(k-1) : ℝ)+1 = k := by exact_mod_cast Nat.sub_add_cancel hk
    have h := hu N (by omega) hpow
    rw [e] at h
    have hc : (total cs N : ℝ) ≤ total ds N := by
      exact_mod_cast hmin ds hv (by omega)
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' (show (0 : ℝ) ≤ k by positivity)) hn'.le
    unfold mean
    rw [div_le_iff₀ hn']
    linarith

/-- Quantitative relative error. No restriction on how k varies with N. -/
theorem relative_error {N k : ℕ} {cs : List ℕ} {t : ℝ} (hk : 1 ≤ k)
    (hn : k ≤ N) (ht : 1 ≤ t) (root : t^k = N) (opt : Optimal N k cs) :
    |mean cs N / ((k : ℝ)*t/2) - 1| ≤ 2/t := by
  obtain ⟨hl,hu⟩ := uniform_optimum hk hn ht root opt
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht' : 0 < t := by linarith
  have h : 0 < (k : ℝ)*t/2 := by positivity
  have e : 2/t*((k : ℝ)*t/2) = k := by field_simp
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h]
    linarith
  · have hh := (div_le_one h).mpr hu
    linarith [show (0 : ℝ) ≤ 2/t by positivity]

end Coins
