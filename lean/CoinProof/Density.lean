import CoinProof.Oscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Coins

theorem near_root {m : ℕ} (hm : 2 ≤ m) {y : ℝ} (hy : 1 ≤ y) :
    ∃ (n : ℕ) (t : ℝ), t^(m+1) = n ∧ y ≤ t ∧ (t-y)*y ≤ 1 := by
  let n := ⌈y^(m+1)⌉₊
  let t := (n:ℝ)^((↑(m+1):ℝ)⁻¹)
  have hn : y^(m+1) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) < y^(m+1)+1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t^(m+1) = n := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hl : y ≤ t := by
    by_contra! h
    have := pow_lt_pow_left₀ h ht (by omega : m+1 ≠ 0)
    linarith
  refine ⟨n,t,he,hl,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ y) hl m) ht
  have h₂ := mul_le_mul_of_nonneg_left (le_self_pow₀ hy (by omega : m ≠ 0))
    (sub_nonneg.mpr hl)
  rw [pow_succ] at he hn'
  linarith

theorem phase_dense {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (B : ℝ) (hb : 1 ≤ B) :
    ∃ (n : ℕ) (t : ℝ), t^(m+1) = n ∧ B ≤ t ∧
      |center m t ^ 2 - δ^2| ≤ ((m:ℝ)+1)/B := by
  obtain ⟨l,hl⟩ := exists_nat_gt (((m:ℝ)+1)*B)
  let y := ((l:ℝ)+m/2+δ)/((m:ℝ)+1)
  have hp : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hy : B ≤ y := (le_div_iff₀ hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  obtain ⟨n,t,hr,ht,he⟩ := near_root hm (hb.trans hy)
  refine ⟨n,t,hr,hy.trans ht,?_⟩
  let z := ((m:ℝ)+1)*(t-y)
  have hz : 0 ≤ z := mul_nonneg hp.le (sub_nonneg.mpr ht)
  have hz' : z ≤ ((m:ℝ)+1)/B := by
    rw [le_div_iff₀ (by linarith : 0 < B)]
    unfold z
    rw [mul_assoc]
    exact mul_le_of_le_one_right hp.le ((mul_le_mul_of_nonneg_left hy
      (sub_nonneg.mpr ht)).trans he)
  let s := ((m:ℝ)+1)*t-(m:ℝ)/2
  have hs : s-(l:ℝ) = δ+z := by
    have hh : y*((m:ℝ)+1) = (l:ℝ)+m/2+δ := by unfold y; field_simp
    unfold s z
    linarith
  have hc : |center m t| ≤ δ+z := by
    have hh := round_le s (l:ℤ)
    rw [Int.cast_natCast,hs,abs_of_nonneg (add_nonneg hd hz)] at hh
    exact hh
  have hlow : δ^2 ≤ (center m t-z)^2 := by
    have hgap : center m t-z = δ + (↑((l:ℤ)-round s):ℝ) := by
      change s - ↑(round s) - z = _
      rw [Int.cast_sub,Int.cast_natCast]
      linarith
    rw [hgap]
    generalize (l:ℤ)-round s = i
    rcases le_or_gt 0 i with hi|hi
    · have h' : (0:ℝ) ≤ i := by exact_mod_cast hi
      nlinarith
    · have h' : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
      nlinarith
  have hbound := center_bound m t
  have h₁ := phase_shift δ (center m t) z hz (by nlinarith) hlow
  have h₂ : (center m t)^2 - δ^2 ≤ z := by
    have hh := mul_le_mul_of_nonneg_right (show |center m t|-δ ≤ z by linarith)
      (add_nonneg (abs_nonneg (center m t)) hd)
    nlinarith [sq_abs (center m t),mul_le_of_le_one_right hz
      (show |center m t|+δ ≤ 1 by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩



def peak (m : ℕ) : ℝ := (5*(m+1 : ℝ)-1)/8
def saving (m : ℕ) (t : ℝ) (cs : List ℕ) (n : ℕ) := ((m:ℝ)+1)*t/2 - mean cs n

/-- Arbitrarily large indices in every open neighborhood. -/
def Accumulates (m : ℕ) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ (n : ℕ) (t : ℝ) (cs : List ℕ),
    L ≤ n ∧ m+1 ≤ n ∧ 1 ≤ t ∧ t^(m+1) = n ∧ Optimal n (m+1) cs ∧
    |saving m t cs n - s| < ε

theorem save_est {n m : ℕ} {cs : List ℕ} {t : ℝ} (hm : 2 ≤ m)
    (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (hr : t^(m+1) = n) (opt : Optimal n (m+1) cs) :
    |saving m t cs n - (peak m - center m t ^ 2/(2*m))| ≤ remainderK m/t := by
  have hh := (oscillation hm hn ht hr opt).2
  rw [← abs_neg]
  convert hh using 2
  unfold saving peak target
  ring

theorem cluster_iff {m : ℕ} (hm : 2 ≤ m) (s : ℝ) :
    Accumulates m s ↔ peak m - 1/(8*m) ≤ s ∧ s ≤ peak m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : (1:ℝ) ≤ 2*m := by linarith
  have hd' : (0:ℝ) < 2*m := by linarith
  constructor
  · intro h
    suffices ∀ ε : ℝ, 0 < ε → peak m - 1/(8*m) - 2*ε ≤ s ∧ s ≤ peak m + 2*ε by
      constructor
      · by_contra! h'
        have := (this ((peak m - 1/(8*m)-s)/4) (by linarith)).1
        linarith
      · by_contra! h'
        have := (this ((s-peak m)/4) (by linarith)).2
        linarith
    intro ε he
    let B := max (threshold m) (remainderK m/ε)
    obtain ⟨L,hL⟩ := exists_nat_gt (B^(m+1))
    obtain ⟨n,t,cs,hl,hn,ht,hr,ho,hc⟩ := h ε he L
    have ht' : 0 < t := by linarith
    have hb : B ≤ t := by
      by_contra! hh
      have h₁ := pow_le_pow_left₀ ht'.le hh.le (m+1)
      have h₂ : (L:ℝ) ≤ n := by exact_mod_cast hl
      linarith
    obtain ⟨htb,he'⟩ := max_le_iff.mp hb
    have h₁ := abs_le.mp (save_est hm hn htb hr ho)
    have h₂ := abs_lt.mp hc
    have h₃ : remainderK m/t ≤ ε := (div_le_iff₀ ht').mpr
      (by linarith [(div_le_iff₀ he).mp he'])
    have h₄ : center m t ^ 2/(2*m) ≤ 1/(8*m) := by
      rw [show (1:ℝ)/(8*m) = (1/2)^2/(2*m) by ring]
      apply div_le_div_of_nonneg_right _ hd'.le
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (center_bound m t) 2
    have h₅ := div_nonneg (sq_nonneg (center m t)) hd'.le
    constructor <;> linarith
  · rintro ⟨hl,hu⟩ ε he L
    let δ := Real.sqrt ((peak m-s)*(2*m))
    have hδ : δ^2 = (peak m-s)*(2*m) :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hu) hd'.le)
    have hu' : δ ≤ 1/2 := by
      have h := mul_le_mul_of_nonneg_right (show peak m-s ≤ 1/(8*m) by linarith) hd'.le
      rw [show (1:ℝ)/(8*m)*(2*m) = 1/4 by field_simp; ring] at h
      nlinarith
    obtain ⟨B,hb⟩ := exists_nat_gt (max (max (threshold m) (L:ℝ))
      (max ((m:ℝ)+1) (max (2*remainderK m/ε) (2*((m:ℝ)+1)/ε))))
    obtain ⟨hh,hj⟩ := max_lt_iff.mp hb
    obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hh
    obtain ⟨hb₃,hj'⟩ := max_lt_iff.mp hj
    obtain ⟨hb₄,hb₅⟩ := max_lt_iff.mp hj'
    have hb' : (1:ℝ) ≤ B := by linarith
    obtain ⟨n,t,hr,ht,hp⟩ := phase_dense hm δ (Real.sqrt_nonneg _) hu' B hb'
    have ht' := hb'.trans ht
    have htn : t ≤ n := by rw [← hr]; exact le_self_pow₀ ht' (by omega)
    have hn : m+1 ≤ n := by exact_mod_cast (show (m:ℝ)+1 ≤ n by linarith)
    obtain ⟨cs,_,ho⟩ := exists_optimal n (m+1) (by omega) hn
    refine ⟨n,t,cs,by exact_mod_cast (show (L:ℝ) ≤ n by linarith),hn,ht',hr,ho,?_⟩
    have h₁ := abs_le.mp (save_est hm hn (hb₁.le.trans ht) hr ho)
    have h₂ : remainderK m/t < ε/2 := (div_lt_iff₀ (by linarith : 0 < t)).mpr
      (by linarith [(div_lt_iff₀ he).mp hb₄,mul_le_mul_of_nonneg_right ht he.le])
    have h₃ : ((m:ℝ)+1)/B < ε/2 := (div_lt_iff₀ (by linarith : (0:ℝ) < B)).mpr
      (by linarith [(div_lt_iff₀ he).mp hb₅])
    have h₄ : |center m t ^ 2/(2*m) - (peak m-s)| < ε/2 := by
      rw [show (peak m-s) = δ^2/(2*m) by rw [hδ]; field_simp,
        ← sub_div,abs_div,abs_of_pos hd']
      exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hd) (hp.trans_lt h₃)
    have h₅ := abs_lt.mp h₄
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Coins
