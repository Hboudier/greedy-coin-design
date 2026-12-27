import CoinProof.Identities
import CoinProof.Phase

namespace Coins

open Finset

/-- Stability of the phase inequality: any near-maximizer has small variance
    and small squared distance slack. No finite-example hypotheses. -/
theorem phase_stability {m : ℕ} (f : Fin m → ℝ) (θ δ ε : ℝ)
    (hm : 0 < (m : ℝ)) (hs : ∑ i, f i = m * θ)
    (hd : δ^2 ≤ ((∑ i, f i) - m/2)^2)
    (hl : (m : ℝ)/4 - δ^2/m - ε ≤ ∑ i, f i * (1-f i)) :
    (∑ i, (f i - θ)^2) ≤ ε ∧
      ((∑ i, f i) - m/2)^2 ≤ δ^2 + m*ε := by
  rw [phase_identity f θ hs] at hl
  rw [hs] at hd ⊢
  have hn : 0 ≤ ∑ i, (f i - θ)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (m : ℝ) * θ * (1-θ) = m/4 - (m*θ-m/2)^2/m := by
    field_simp
    ring
  rw [he] at hl
  have hd' := div_le_div_of_nonneg_right hd hm.le
  constructor
  · linarith
  · have hh : ((m : ℝ)*θ-m/2)^2/m ≤ δ^2/m + ε := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh hm.le
    have hm' : (m : ℝ) ≠ 0 := ne_of_gt hm
    rw [add_mul, div_mul_cancel₀ _ hm', div_mul_cancel₀ _ hm'] at hh'
    linarith only [hh']


/-- Twice the two-coin prefix polynomial in a fixed quotient cell. -/
def cellBlockTwice (a p c : ℤ) := a*p*(p-1)+2*p*c+p*a*(a-1)+c*(c-1)

def threeCellTwice (a p q A e h c : ℤ) : ℤ :=
  let b := a*p+c
  let r := a*A+e-q*b
  b*q*(q-1)+2*q*r+q*cellBlockTwice a p c+
    cellBlockTwice a (A-q*p-c+h) (e+(a-q)*c-a*h)

/-- Strict cell convexity follows from this exact second difference. -/
theorem three_cell_second_diff (a p q A e h c : ℤ) :
    threeCellTwice a p q A e h (c+2) - 2*threeCellTwice a p q A e h (c+1) +
    threeCellTwice a p q A e h c = 2*((a-q)*(a-q-1)+2*q) := by
  unfold threeCellTwice cellBlockTwice
  ring

theorem three_cell_curvature_pos (a q : ℤ) (hq : 0 < q) :
    0 < (a-q)*(a-q-1)+2*q := by
  have h : 0 ≤ (a-q)*(a-q-1) := by
    by_cases hd : a-q ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hd (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

theorem near_cube_cell_delta (m w e h c : ℤ) :
    threeCellTwice m m (m-1) (m^2+w) e h (c+1) -
      threeCellTwice m m (m-1) (m^2+w) e h c =
    2*(m-1)*(2*c+1-(m+w+h)) := by
  unfold threeCellTwice cellBlockTwice
  ring

end Coins
