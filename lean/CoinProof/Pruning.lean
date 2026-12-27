import CoinProof.Control
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace Coins

/-- Drop d high layers, ending at the prefix with remaining list ds and endpoint a. -/
inductive Prefix : List ℕ → ℕ → List ℕ → ℕ → ℕ → Prop
  | here (ds : List ℕ) (a : ℕ) : Prefix ds a ds a 0
  | step {cs ds : List ℕ} {a b n d : ℕ} : Prefix cs b ds a d →
      Prefix (b::cs) n ds a (d+1)

def ratioProduct (U : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => (1+2*U)*ratioProduct (2*U) d

theorem ratioProduct_pos {U : ℝ} (h : 0 ≤ U) (d : ℕ) : 0 < ratioProduct U d := by
  induction d generalizing U with
  | zero => simp [ratioProduct]
  | succ d ih =>
    rw [ratioProduct]
    exact mul_pos (by linarith) (ih (by linarith))

/-- The first two pruning inequalities, before the exact cross multiplication. -/
theorem prefix_bounds {cs ds : List ℕ} {n a d : ℕ} {U : ℝ}
    (p : Prefix cs n ds a d) (v : Valid cs n) (h : mean cs n ≤ U) :
    Valid ds a ∧ mean ds a ≤ 2^d*U ∧ (n:ℝ) ≤ a*ratioProduct U d := by
  induction p generalizing U with
  | here ds a => simpa [ratioProduct] using And.intro v h
  | @step cs ds a b n d p ih =>
    have hv := valid_up v.2.2 (Nat.sub_le b 1)
    have hpos := vp hv
    obtain ⟨hl,hu,_⟩ := step_control v
    have hl' : mean cs b ≤ 2*U := by linarith only [hl,h]
    obtain ⟨v',h₁,h₂⟩ := ih hv hl'
    have hU : 0 ≤ U := (mean_nn _ _).trans h
    have hratio : (n:ℝ)/b ≤ 1+2*U := by linarith only [hu,h]
    refine ⟨v',?_,?_⟩
    · simpa [pow_succ,mul_assoc] using h₁
    · rw [ratioProduct]
      calc
        (n:ℝ) = ((n:ℝ)/b)*b := by field_simp
        _ ≤ (1+2*U)*(a*ratioProduct (2*U) d) :=
          mul_le_mul hratio h₂ hpos.le (by linarith)
        _ = _ := by ring

/-- The exact integer comparison used in the second pruning test. -/
theorem prefix_total {cs ds : List ℕ} {n a d S : ℕ}
    (p : Prefix cs n ds a d) (v : Valid cs n) (h : total cs n ≤ S) :
    n*total ds a ≤ S*a*2^d := by
  have hh : mean cs n ≤ (S:ℝ)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (vp v).le
  obtain ⟨va,hmean,_⟩ := prefix_bounds p v hh
  have hm : (total ds a:ℝ)/a ≤ 2^d*(S/n) := hmean
  rw [← mul_div_assoc,div_le_div_iff₀ (vp va) (vp v)] at hm
  have hreal : (n:ℝ)*total ds a ≤ S*a*2^d := by linarith only [hm]
  exact_mod_cast hreal

/-- The next denomination cannot be smaller than the ceiling forced by the
remaining product or larger than the floor allowed by its current ratio. -/
theorem prefix_next {cs ds : List ℕ} {n a b d : ℕ} {U : ℝ}
    (p : Prefix cs n (a::ds) b d) (v : Valid cs n) (h : mean cs n ≤ U) :
    ⌈(n:ℝ)/ratioProduct U d⌉ ≤ (b:ℤ) ∧
      (b:ℤ) ≤ ⌊(a:ℝ)*(1+2^(d+1)*U)⌋ := by
  obtain ⟨vb,hmean,hprod⟩ := prefix_bounds p v h
  have hU : 0 ≤ U := (mean_nn _ _).trans h
  have ha := vp (valid_up vb.2.2 (Nat.sub_le a 1))
  constructor
  · rw [Int.ceil_le,Int.cast_natCast,div_le_iff₀ (ratioProduct_pos hU d)]
    exact hprod
  · rw [Int.le_floor,Int.cast_natCast]
    have hu := (step_control vb).2.1
    have hh : (b:ℝ)/a ≤ 1+2^(d+1)*U := by
      rw [pow_succ]
      linarith only [hu,hmean]
    have H := (div_le_iff₀ ha).mp hh
    linarith only [H]

end Coins
