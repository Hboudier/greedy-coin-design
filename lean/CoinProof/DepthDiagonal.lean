import CoinProof.DepthSecant

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- Diagonal C relative to a solution x. At an actual system the reference
prefix is exactly N ε^k. -/
def diagonalResidual (d k : ℕ) (a : ℕ → ℕ → ℝ) (ε : ℝ) (x : ℕ → ℝ) (b : ℝ) :=
  endpointDiff d a ε (fun _ => b) x k

def diagonalStep (C : ℝ → ℝ) (b : ℝ) := b-C b/(C 1-C 0)

/-- Starting at zero, step one gives the linear interpolant. -/
def diagonalCenter (C : ℝ → ℝ) := diagonalStep C (diagonalStep C (diagonalStep C 0))

def activeTotal (d k : ℕ) (x : ℕ → ℝ) := ∑ j ∈ Ico (d+1) (k+1), x j

private theorem active_const_sum (d k : ℕ) (b : ℝ) :
    (∑ _j ∈ Ico (d+1) (k+1), b) = ((k-d:ℕ):ℝ)*b := by
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show k+1-(d+1)=k-d by omega]

/-- At every step, a bounded input with residual O(δ) produces a bounded
output with residual O(εδ). The secant estimate is local to the two
bounded families, even if the diagonal is a nonlinear polynomial. -/
private theorem diagonal_improve {α : Type*} (l : Filter α) (ε δ : α → ℝ)
    (C : α → ℝ → ℝ) (n : ℝ) (hn : n ≠ 0) (he : Tendsto ε l (nhds 0))
    (hD : (fun z => C z 1-C z 0-n) =O[l] ε)
    (sec : ∀ (u v : α → ℝ), ClosePair l δ u v →
      (fun z => C z (u z)-C z (v z)-n*(u z-v z)) =O[l] fun z => ε z*δ z)
    (b : α → ℝ) (hb : b =O[l] fun _ => (1:ℝ))
    (hδ : δ =O[l] fun _ => (1:ℝ)) (h : (fun z => C z (b z)) =O[l] δ) :
    ((fun z => diagonalStep (C z) (b z)) =O[l] fun _ => (1:ℝ)) ∧
    ((fun z => C z (diagonalStep (C z) (b z))) =O[l] fun z => ε z*δ z) := by
  let D z := C z 1-C z 0
  let u z := diagonalStep (C z) (b z)
  have lim : Tendsto D l (nhds n) := by
    simpa only [zero_add,sub_add_cancel] using (hD.trans_tendsto he).add (tendsto_const_nhds (x := n))
  have dif : (fun z => u z-b z) =O[l] δ := by
    simpa only [u,diagonalStep,sub_right_comm (b _) _ (b _),sub_self,zero_sub,
      div_eq_mul_inv,D,mul_one] using (h.mul ((lim.inv₀ hn).isBigO_one ℝ)).neg_left
  have bu : u =O[l] fun _ => (1:ℝ) := by
    simpa only [sub_add_cancel] using (dif.trans hδ).add hb
  refine ⟨bu,?_⟩
  apply ((sec u b ⟨bu,hb,dif⟩).sub (hD.mul dif)).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [lim.eventually_ne hn] with z hz
  change C z (u z)-C z (b z)-n*(u z-b z)-(D z-n)*(u z-b z)=C z (u z)
  have e : D z*(u z-b z) = -C z (b z) := by
    change D z*(b z-C z (b z)/D z-b z) = _
    field_simp
    ring
  linarith only [e]

/-- Uniform diagonal sign and cubic residual from the active total and
the normalized digit bounds. Here μ is the *sum* of the active phases. -/
theorem diagonal_search_estimates {α : Type*} (l : Filter α) {d k : ℕ}
    (hd : 1 ≤ d) (hk : d < k) (ε : α → ℝ)
    (a : α → ℕ → ℕ → ℝ) (x : α → ℕ → ℝ)
    (he : Tendsto ε l (nhds 0)) (hne : ∀ᶠ z in l, ε z ≠ 0)
    (ha : ∀ j i, i<j → (fun z => a z j i-(if i+1=j then 1 else 0)) =O[l] ε)
    (hx : ∀ j, (fun z => x z j) =O[l] fun _ => (1:ℝ))
    {m : ℝ} (hm : 0 < m)
    (interior : ∀ᶠ z in l, m ≤ activeTotal d k (x z) ∧
      activeTotal d k (x z) ≤ ((k-d:ℕ):ℝ)-m) :
    let C z := diagonalResidual d k (a z) (ε z) (x z)
    let n : ℝ := ↑(k-d:ℕ)
    (∀ᶠ z in l, C z 0 < 0 ∧ 0 < C z 1 ∧
      m/2 ≤ n*diagonalCenter (C z) ∧ n*diagonalCenter (C z) ≤ n-m/2) ∧
    ((fun z => n*diagonalCenter (C z)-activeTotal d k (x z)) =O[l] ε) ∧
    ((fun z => C z (diagonalCenter (C z))) =O[l] fun z => ε z^3) := by
  let C z := diagonalResidual d k (a z) (ε z) (x z)
  let n : ℝ := ↑(k-d:ℕ)
  let μ z := activeTotal d k (x z)
  have hn : n ≠ 0 := by unfold n; exact_mod_cast (show k-d ≠ 0 by omega)
  have bounded (t : ℝ) := isBigO_const_const t (one_ne_zero : (1:ℝ) ≠ 0) l
  have sec (δ u v : α → ℝ) (h : ClosePair l δ u v) :
      (fun z => C z (u z)-C z (v z)-n*(u z-v z)) =O[l] fun z => ε z*δ z := by
    convert endpoint_secant l hd ε δ a (fun z _ => u z) (fun z _ => v z) he hne ha
      (fun _ => h) k using 1
    funext z
    rw [active_const_sum]
    dsimp only [C,n,diagonalResidual,endpointDiff]
    ring
  have est (u : α → ℝ) (hu : u =O[l] fun _ => (1:ℝ)) :
      (fun z => C z (u z)-(n*u z-μ z)) =O[l] ε := by
    have H := endpoint_secant l hd ε (fun _ => 1) a (fun z _ => u z) x he hne ha
      (fun j => ⟨hu,hx j,hu.sub (hx j)⟩) k
    simpa only [C,diagonalResidual,μ,activeTotal,n,sum_sub_distrib,active_const_sum,mul_one] using H
  have hD : (fun z => C z 1-C z 0-n) =O[l] ε := by
    have h := sec (fun _ => 1) (fun _ => 1) (fun _ => 0)
      ⟨bounded 1,bounded 0,(bounded 1).sub (bounded 0)⟩
    simpa only [sub_zero,mul_one] using h
  have e₀ := est _ (bounded 0)
  have e₁ := est _ (bounded 1)
  have base : (fun z => C z 0) =O[l] fun _ => (1:ℝ) := by
    have hμ : μ =O[l] fun _ => (1:ℝ) := IsBigO.sum fun j _ => hx j
    simpa only [mul_zero,zero_sub,sub_neg_eq_add,add_sub_cancel_right] using
      (e₀.trans (he.isBigO_one ℝ)).sub hμ
  have H := diagonal_improve l ε (fun _ => 1) C n hn he hD (sec _) _ (bounded 0) (bounded 1) base
  simp only [mul_one] at H
  have I := diagonal_improve l ε ε C n hn he hD (sec _) _ H.1 (he.isBigO_one ℝ) H.2
  have J := diagonal_improve l ε (fun z => ε z*ε z) C n hn he hD (sec _) _ I.1
    ((he.mul he).isBigO_one ℝ) I.2
  have err : (fun z => C z (diagonalCenter (C z))) =O[l] fun z => ε z^3 := by
    simpa only [diagonalCenter,pow_succ,pow_zero,one_mul,mul_assoc] using J.2
  have h₃ : (fun z => ε z^3) =O[l] ε := by
    apply small_power l ε _ (by decide)
    filter_upwards [he.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))] with z hz
    simpa [Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hz))
  have approx : (fun z => n*diagonalCenter (C z)-μ z) =O[l] ε := by
    simpa only [diagonalCenter,sub_sub_cancel] using (err.trans h₃).sub (est _ J.1)
  refine ⟨?_,approx,err⟩
  have small {f : α → ℝ} (hf : f =O[l] ε) : ∀ᶠ z in l, |f z| < m/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
      (hf.trans_tendsto he).eventually (Metric.ball_mem_nhds 0 (half_pos hm))
  filter_upwards [interior,small e₀,small e₁,small approx] with z h h₀ h₁ h₂
  change m ≤ μ z ∧ μ z ≤ n-m at h
  change C z 0 < 0 ∧ 0 < C z 1 ∧ m/2 ≤ n*diagonalCenter (C z) ∧
    n*diagonalCenter (C z) ≤ n-m/2
  obtain ⟨a₀,b₀⟩ := abs_lt.mp h₀
  obtain ⟨a₁,b₁⟩ := abs_lt.mp h₁
  obtain ⟨a₂,b₂⟩ := abs_lt.mp h₂
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end Coins
