import CoinProof.Near
import CoinProof.ClosingRatio

noncomputable section
namespace Coins

def U (m : ℕ) : ℝ := 256*((m:ℝ)+1)^3

theorem candidate {m n : ℕ} {t : ℝ} (hm : 2 ≤ m)
    (ht : 8 ≤ t) (big : 2*linearRadius (m-1) ≤ t) (root : t^(m+1) = n) :
    ∃ ds, Valid ds n ∧ ds.length = m ∧
      mean ds n ≤ target m t (center m t) + U m/t := by
  obtain ⟨θ,hθ,hθ',hz,he⟩ := choose_phase hm t
  obtain ⟨cs,a,hlen,hv,ha,hb,hc⟩ := rounded_prefix ht hθ hθ' (m-1)
  have hl : (a::cs).length = m := by rw [List.length_cons]; omega
  have hr : t^((a::cs).length+1) = n := by rw [hl,root]
  rw [← hlen] at big
  obtain ⟨v,b⟩ := finish_prefix_linear ht hv hb hr big
  have hp : 0 < t := by linarith
  have hd : 0 ≤ linearRadius cs.length := by unfold linearRadius; positivity
  have h₁ := (abs_le.mp (approx_cost hp hd v b hr)).2
  have h₂ := energy_upper hp v b
  have h₃ := matched_phase hp hθ hθ'.le v hr hc (by rw [hl]; exact hz)
  rw [hl,hlen] at h₁ h₂ h₃
  refine ⟨a::cs,v,hl,?_⟩
  rw [he]
  have h₄ : 4*(↑(m-1):ℝ)/t ≤ 4*m/t :=
    div_le_div_of_nonneg_right (by exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m 1) (by norm_num)) hp.le
  have h₅ : ((m:ℝ)+1)*(2*linearRadius (m-1)^2/t) + (4*m/t)/2 +
      errK m*(linearRadius (m-1)+1)/t ≤ U m/t := by
    rw [show ((m:ℝ)+1)*(2*linearRadius (m-1)^2/t) + (4*m/t)/2 +
        errK m*(linearRadius (m-1)+1)/t =
        (((m:ℝ)+1)*(2*linearRadius (m-1)^2) + 2*m +
          errK m*(linearRadius (m-1)+1))/t by ring]
    apply div_le_div_of_nonneg_right _ hp.le
    unfold U linearRadius errK
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    have hpos : (0:ℝ) ≤ m := by positivity
    nlinarith only [hpos,sq_nonneg (m:ℝ),show 0 ≤ (m:ℝ)^3 by positivity]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem direct_upper {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (ht : 8 ≤ t) (big : 2*linearRadius (m-1) ≤ t)
    (root : t^(m+1) = n) (opt : Optimal n (m+1) cs) :
    mean cs n ≤ target m t (center m t) + U m/t := by
  obtain ⟨ds,v,hl,hu⟩ := candidate hm ht big root
  exact le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast opt.2.2 ds v (by omega) : (total cs n:ℝ) ≤ total ds n)
    (show (0:ℝ) ≤ n by positivity)) hu

def threshold (m : ℕ) := max 8 (max (2*linearRadius (m-1)) (4*firstK m))
def width (m : ℕ) := 32*errK m + Real.sqrt (32*(U m + errK m))
def remainderK (m : ℕ) := max (U m) (errK m*(width m+1))

theorem oscillation {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (root : t^(m+1) = n) (opt : Optimal n (m+1) cs) :
    spread t cs n ≤ width m ∧
    |mean cs n - target m t (center m t)| ≤ remainderK m/t := by
  obtain ⟨ht8,hbig⟩ := max_le_iff.mp ht
  obtain ⟨hb,hf⟩ := max_le_iff.mp hbig
  have ht1 : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have hc := (uniform_optimum (by omega) hn ht1 root opt).2
  have hu := direct_upper hm ht8 hb root opt
  have hlen : cs.length = m := Nat.succ.inj opt.2.1
  subst hlen
  push_cast at hc
  have v := opt.1
  have b := initial_band ht1 v root hc hf
  obtain ⟨hz,hq⟩ := energy_bounds hp (by norm_num : (0:ℝ) ≤ 2) v
    (b.imp (fun _ hx => hx.2.1))
  have hl := direct_lower hp (spread_nn t cs n) v b root hm
  have hK : 0 ≤ errK cs.length := by unfold errK; positivity
  have hU : 0 ≤ U cs.length := by unfold U; positivity
  exact window_conclusion t (spread t cs n) (energy t cs n) (errK cs.length)
    (U cs.length) (mean cs n) (target cs.length t (center cs.length t)) hp hK hU hz
    (by linarith only [hq,mul_nonneg hp.le hz]) hl hu

theorem optimal_growth {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (root : t^(m+1) = n) (opt : Optimal n (m+1) cs)
    (i j : ℕ) (h : i+j+1 = m) :
    |((cs[i]'(by have := opt.2.1; omega)):ℝ)-t^(j+1)| ≤
      (2^(j+1)-1)*width m*t^j := by
  have hw := (oscillation hm hn ht root opt).1
  have ht1 : 1 ≤ t := by linarith [(max_le_iff.mp ht).1]
  have hc := (uniform_optimum (by omega) hn ht1 root opt).2
  have hf := (max_le_iff.mp (max_le_iff.mp ht).2).2
  have hlen : cs.length = m := Nat.succ.inj opt.2.1
  subst hlen
  push_cast at hc
  have b := initial_band ht1 opt.1 root hc hf
  exact coin_growth (by linarith) ((spread_nn t cs n).trans hw) opt.1
    (b.imp fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans hw⟩) i j h

end Coins
