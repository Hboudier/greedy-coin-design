import CoinProof.Audit
import CoinProof.Minima

noncomputable section
namespace Coins

theorem signed_column_step {cs : List ℕ} {a d : ℕ}
    (v : Valid (d::cs) a) (L : ℕ) :
    J (d::cs) a L = -(a:ℝ)*((a:ℝ)/d-1)*P (frac a L)/2 +
      (J cs d (L%a) - frac a L * J cs d a) := by
  have hv := valid_up v.2.2 (Nat.sub_le d 1)
  have ha := vp v
  rw [← column_eq v, column, column_eq hv, ← column_correction hv, column_eq hv]
  field_simp
  ring

end Coins
