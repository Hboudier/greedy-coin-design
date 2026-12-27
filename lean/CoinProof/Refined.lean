import CoinProof.ThirdOrder

namespace Coins

/-- Transferring one integer unit from a larger to a smaller center
    preserves the total and decreases half the quadratic energy. -/
theorem lattice_transfer_energy (u v : ℝ) :
    ((u-1)^2+(v+1)^2-u^2-v^2)/2 = 1-u+v := by ring

/-- The non-first/non-last exchanges cannot be offset by the linear
    and nested phase losses if their total disturbance is at most θ/2. -/
theorem lattice_transfer_gap (θ d : ℝ) (hd : d ≤ θ/2) :
    -θ+θ*(1-θ)/2+d ≤ -θ^2/2 := by nlinarith only [hd]

theorem lattice_endpoint_gap (θ : ℝ) :
    -θ+θ*(1-θ) = -θ^2 := by ring

/-- Exact deviation of a product under changing its two factors;
    iteration gives the simultaneous denomination error bound. -/
theorem ratio_product_difference (a b u v : ℝ) :
    (a+u)*(b+v)-a*b = u*(b+v)+a*v := by ring

/-- Exact second coefficient of the adjacent ratio expansion,
    in a form that avoids division. -/
theorem fourth_ratio_algebra (t x y : ℝ) :
    t^2*(t+x-1) =
      (t+y)*(t^2+t*(x-y-1)-y*(x-y-1)) + y^2*(x-y-1) := by
  ring

/-- Squared circle distances change by at most θ(1-θ) under
a shift of θ. Inputs are ordered distances and the two triangle bounds. -/
theorem circle_square_shift (x y θ : ℝ) (hy : y ≤ 1/2)
    (h : y-x ≤ θ) (h' : y-x ≤ 1-θ) (hxy : x ≤ y) :
    y^2-x^2 ≤ θ*(1-θ) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'),
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]

/-- A middle slot takes priority over an endpoint even after the
nested phase perturbation. The gap is strict for at least two slots. -/
theorem middle_priority (θ r loss : ℝ) (hp : 0 < θ) (hq : θ < 1)
    (hr : 2 ≤ r) (hl : 2*r*loss ≤ θ*(1-θ)) :
    loss - θ*(1-θ)/2 ≤ -(θ*(1-θ))/4 := by
  have hpos : 0 < θ*(1-θ) := mul_pos hp (by linarith)
  by_contra h
  have hbig : 0 < loss := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hbig.le, hl, h]

/-- A separable quadratic with a bounded perturbation on a lattice
of fixed sum. Local optimality under a unit transfer bounds the spread. -/
theorem offset_spread (x y a b old new budget : ℝ)
    (h : (x^2+y^2)/2+a*x+b*y+old ≤
      ((x-1)^2+(y+1)^2)/2+a*(x-1)+b*(y+1)+new)
    (hb : new-old ≤ budget) :
    x+a-(y+b) ≤ 1+budget := by
  linarith only [h, hb]

theorem offset_radius (s : ℝ) (hs : 1 ≤ s) :
    (s+1)*(8*s+1) < (s+2)*(8*s) := by
  nlinarith

end Coins
