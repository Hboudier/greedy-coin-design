import CoinProof.Discrepancy
import Mathlib.Algebra.Order.Round
import CoinProof.Window
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Coins
open Finset

def phases : (cs : List ℕ) → ℕ → Fin cs.length → ℝ
  | [], _ => Fin.elim0
  | a::cs, n => Fin.cases (frac a n) (phases cs a)

def phaseSum (cs : List ℕ) (n : ℕ) := ∑ i, P (phases cs n i)
def mass (cs : List ℕ) (n : ℕ) := ∑ i, phases cs n i

theorem phase_cons (cs : List ℕ) (a n : ℕ) :
    phaseSum (a::cs) n = P (frac a n)+phaseSum cs a := by
  simp [phaseSum, phases, Fin.sum_univ_succ]

theorem mass_cons (cs : List ℕ) (a n : ℕ) :
    mass (a::cs) n = frac a n + mass cs a := by
  simp [mass, phases, Fin.sum_univ_succ]

theorem mass_int {cs : List ℕ} {n : ℕ} (v : Valid cs n) :
    ∃ z : ℤ, ratioSum cs n = mass cs n + z := by
  induction cs generalizing n with
  | nil => exact ⟨n,by simp [mass,ratioSum]⟩
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    obtain ⟨z,hz⟩ := ih hv
    refine ⟨↑(n/a : ℕ)+z,?_⟩
    rw [ratioSum, mass_cons, hz, frac_eq (vp hv)]
    rw [Int.cast_add,Int.cast_natCast]
    ring

def errK (m : ℕ) : ℝ := 3*((m:ℝ)+1)^2

theorem approx {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n) :
    |errorSum cs n + phaseSum cs n/2| * t ≤ errK cs.length*(D+1) := by
  unfold errK
  induction cs generalizing n with
  | nil => simp [phaseSum,errorSum]; linarith
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have h := ih hv b.2
    have hu := layer_sharp ht v b
    rw [phase_cons, errorSum,List.length_cons]
    rw [show correction cs a n + errorSum cs a + (P (frac a n)+phaseSum cs a)/2 =
      (correction cs a n+P (frac a n)/2)+(errorSum cs a+phaseSum cs a/2) by ring]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht.le).trans
    push_cast
    nlinarith only [hu,h,hd,show 0 ≤ (cs.length:ℝ)*D by positivity,
      show 0 ≤ (cs.length:ℝ) by positivity]

theorem approx_cost {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n)
    (root : t^(cs.length+1) = n) :
    |mean cs n - (((cs.length+1:ℝ)*t + energy t cs n - (cs.length+1:ℝ))/2 -
      phaseSum cs n/2)| ≤ errK cs.length*(D+1)/t := by
  rw [signed_total cs n v, root_energy ht v root,le_div_iff₀ ht]
  convert approx ht hd v b using 3
  ring

def center (m : ℕ) (t : ℝ) : ℝ :=
  let s := (m+1 : ℝ)*t - (m:ℝ)/2
  s - round s

theorem center_bound (m : ℕ) (t : ℝ) : |center m t| ≤ 1/2 :=
  abs_sub_round _

theorem direct_lower {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n)
    (root : t^(cs.length+1) = n) (hm : 2 ≤ cs.length) :
    target cs.length t (center cs.length t) + energy t cs n/4 -
      errK cs.length*(D+1)/t ≤ mean cs n := by
  have hc := (energy_bounds ht (by norm_num : (0:ℝ) ≤ 2) v
    (b.imp (fun _ hx => hx.2.1))).1
  apply lower_window hm _ _ _ _ _ (phases cs n) hc
  · have hh := center_bound cs.length t
    nlinarith [sq_abs (center cs.length t),abs_nonneg (center cs.length t)]
  · obtain ⟨z,hz⟩ := mass_int v
    change _ ≤ (mass cs n - (cs.length:ℝ)/2 - energy t cs n)^2
    rw [root_energy ht v root, hz]
    have h : |center cs.length t| ≤ |((cs.length+1:ℝ)*t - (cs.length:ℝ)/2) - z| :=
      round_le _ z
    rw [show mass cs n - (cs.length:ℝ)/2 -
        (mass cs n + z - (cs.length+1:ℝ)*t) =
        ((cs.length+1:ℝ)*t - (cs.length:ℝ)/2) - z by ring]
    exact sq_le_sq.mpr h
  · have h := (abs_le.mp (approx_cost ht hd v b root)).1
    unfold phaseSum P at h
    linarith only [h]

end Coins
