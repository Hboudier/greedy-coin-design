import CoinProof.DepthFraction
import CoinProof.Model

noncomputable section
namespace Coins
open Asymptotics Filter Topology

/-- Contribution of one retained quadratic to the gradient of B.
Here u is the scaled derivative of the fraction and v the derivative
of its coefficient divided by ε^r. -/
def quadraticPartial (a h u v : ℝ) := a*(h-1/2)*u-v*P h/2

theorem retained_quadratic_derivative (a h : ℝ → ℝ) (z u v e : ℝ) (he : e ≠ 0)
    (ha : HasDerivAt a (e*v) z) (hh : HasDerivAt h (e*u) z) :
    HasDerivAt (fun w => -(a w)*P (h w)/(2*e)) (quadraticPartial (a z) (h z) u v) z := by
  have hp := hh.mul ((hasDerivAt_const z (1:ℝ)).sub hh)
  have hc := (ha.neg.mul hp).div_const (2*e)
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.neg_apply] at hc
  convert hc using 1
  unfold quadraticPartial P
  field_simp
  ring

theorem retained_quadratic_gradient_error {α : Type*} (l : Filter α)
    (ε a h u v : α → ℝ) (δ : ℝ) (he : Tendsto ε l (nhds 0))
    (ha : (fun z => a z-1) =O[l] ε) (hh : h =O[l] fun _ => (1:ℝ))
    (hu : (fun z => u z-δ) =O[l] ε) (hv : v =O[l] ε) :
    (fun z => quadraticPartial (a z) (h z) (u z) (v z)-(h z-1/2)*δ) =O[l] ε := by
  have hb : u =O[l] fun _ => (1:ℝ) := by
    simpa only [sub_add_cancel] using
      (hu.trans (he.isBigO_one ℝ)).add (isBigO_const_const δ one_ne_zero l)
  have hx := hh.sub (isBigO_const_const (1/2:ℝ) one_ne_zero l)
  have hp := hh.mul ((isBigO_const_const (1:ℝ) one_ne_zero l).sub hh)
  have h₁ := (ha.mul hx).mul hb
  have h₂ := hx.mul hu
  have h₃ := (hv.mul hp).const_mul_left (1/2:ℝ)
  simp only [mul_one,one_mul] at h₁ h₂ h₃
  convert (h₁.add h₂).sub h₃ using 1
  funext z
  unfold quadraticPartial P
  ring

def quadraticMixed (a h u v da dh du dv : ℝ) :=
  da*(h-1/2)*u+a*dh*u+a*(h-1/2)*du-dv*P h/2+v*(h-1/2)*dh

theorem retained_quadratic_mixed (a h u v : ℝ → ℝ) (z da dh du dv : ℝ)
    (ha : HasDerivAt a da z) (hh : HasDerivAt h dh z)
    (hu : HasDerivAt u du z) (hv : HasDerivAt v dv z) :
    HasDerivAt (fun w => quadraticPartial (a w) (h w) (u w) (v w))
      (quadraticMixed (a z) (h z) (u z) (v z) da dh du dv) z := by
  have hp := hh.mul ((hasDerivAt_const z (1:ℝ)).sub hh)
  have hc := ((ha.mul (hh.sub_const (1/2))).mul hu).sub ((hv.mul hp).div_const 2)
  simp only [Pi.mul_apply,Pi.sub_apply] at hc
  convert hc using 1
  unfold quadraticMixed P
  ring

theorem retained_quadratic_hessian_error {α : Type*} (l : Filter α)
    (ε a h u v da dh du dv : α → ℝ) (δ η : ℝ) (he : Tendsto ε l (nhds 0))
    (ha : (fun z => a z-1) =O[l] ε) (hh : h =O[l] fun _ => (1:ℝ))
    (hu : (fun z => u z-δ) =O[l] ε) (hv : v =O[l] ε)
    (hda : da =O[l] ε) (hdh : (fun z => dh z-η) =O[l] ε)
    (hdu : du =O[l] ε) (hdv : dv =O[l] ε) :
    (fun z => quadraticMixed (a z) (h z) (u z) (v z) (da z) (dh z) (du z) (dv z)-η*δ)
      =O[l] ε := by
  have bound (f : α → ℝ) (c : ℝ) (hf : (fun z => f z-c) =O[l] ε) :
      f =O[l] fun _ => (1:ℝ) := by
    simpa only [sub_add_cancel] using
      (hf.trans (he.isBigO_one ℝ)).add (isBigO_const_const c one_ne_zero l)
  have hb := bound u δ hu
  have hy := bound dh η hdh
  have hx := hh.sub (isBigO_const_const (1/2:ℝ) one_ne_zero l)
  have hp := hh.mul ((isBigO_const_const (1:ℝ) one_ne_zero l).sub hh)
  have h₁ := (hda.mul hx).mul hb
  have h₂ := (ha.mul hy).mul hb
  have h₃ := hdh.mul hb
  have h₄ := hu.const_mul_left η
  have h₅ := ((bound a 1 ha).mul hx).mul hdu
  have h₆ := (hdv.mul hp).const_mul_left (1/2:ℝ)
  have h₇ := (hv.mul hx).mul hy
  simp only [mul_one,one_mul] at h₁ h₂ h₃ h₅ h₆ h₇
  convert (((((h₁.add h₂).add h₃).add h₄).add h₅).sub h₆).add h₇ using 1
  funext z
  unfold quadraticMixed P
  ring

end Coins
