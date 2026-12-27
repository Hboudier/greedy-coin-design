import CoinProof.Formulas
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
namespace Coins

/-- Uniform error on a finite set gives the same error between attained minima. -/
theorem finite_min_error {ι : Type*} {s : Finset ι} {f g : ι → ℝ} {a b : ι} {E : ℝ}
    (ha : a ∈ s) (hb : b ∈ s)
    (hf : ∀ i ∈ s, f a ≤ f i) (hg : ∀ i ∈ s, g b ≤ g i)
    (err : ∀ i ∈ s, |f i-g i| ≤ E) : |f a-g b| ≤ E := by
  obtain ⟨hl, _⟩ := abs_le.mp (err a ha)
  obtain ⟨_, hu⟩ := abs_le.mp (err b hb)
  exact abs_le.mpr ⟨by linarith only [hl,hg a ha],by linarith only [hu,hf b hb]⟩

def twoSet (n : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 n).filter fun a => |(a:ℝ)-t| ≤ 2

theorem mem_twoSet {n a : ℕ} {t : ℝ} :
    a ∈ twoSet n t ↔ 2 ≤ a ∧ a ≤ n ∧ |(a:ℝ)-t| ≤ 2 := by
  classical
  simp [twoSet,and_assoc]

theorem twoSet_card (n : ℕ) (t : ℝ) : (twoSet n t).card ≤ 5 := by
  let l := ⌈t-2⌉₊
  have h : twoSet n t ⊆ Finset.Icc l (l+4) := by
    intro a ha
    obtain ⟨hl,hu⟩ := abs_le.mp (mem_twoSet.mp ha).2.2
    rw [Finset.mem_Icc]
    refine ⟨Nat.ceil_le.mpr (by linarith),?_⟩
    have he := Nat.le_ceil (t-2)
    have hh : (a:ℝ) ≤ (l:ℝ)+4 := by
      change t-2 ≤ (l:ℝ) at he
      linarith only [hu,he]
    exact_mod_cast hh
  exact (Finset.card_le_card h).trans (by rw [Nat.card_Icc]; omega)

theorem twoSet_optimal {n a : ℕ} {t : ℝ} (ht : 0 ≤ t) (root : t^2 = n)
    (opt : Optimal n 2 [a]) : a ∈ twoSet n t :=
  mem_twoSet.mpr ⟨opt.1.1,opt.1.2.1,five_candidates opt ht root⟩

theorem two_optimal_iff {n a : ℕ} {t : ℝ} (hn : 2 ≤ n) (ht : 0 ≤ t) (root : t^2 = n) :
    Optimal n 2 [a] ↔ a ∈ twoSet n t ∧
      ∀ b ∈ twoSet n t, total [a] n ≤ total [b] n := by
  constructor
  · intro h
    refine ⟨twoSet_optimal ht root h, fun b hb => h.2.2 _ ?_ rfl⟩
    obtain ⟨h₁,h₂,_⟩ := mem_twoSet.mp hb
    exact ⟨h₁,h₂,by change 1 ≤ b-1; omega⟩
  · rintro ⟨ha,hmin⟩
    obtain ⟨cs,_,hopt⟩ := exists_optimal n 2 (by decide) hn
    obtain ⟨b,hb⟩ : ∃ b, cs = [b] := by
      cases cs with
      | nil => simp [Optimal] at hopt
      | cons b tail =>
        cases tail with
        | nil => exact ⟨b,rfl⟩
        | cons d tail => have := hopt.2.1; simp at this
    subst cs
    obtain ⟨h₁,h₂,_⟩ := mem_twoSet.mp ha
    exact ⟨⟨h₁,h₂,by change 1 ≤ a-1; omega⟩,rfl,
      fun ds vd hd => (hmin b (twoSet_optimal ht root hopt)).trans (hopt.2.2 ds vd hd)⟩

/-- The two-coins approximation after taking the minimum, including phase boundaries. -/
theorem two_minimum {n a : ℕ} {t : ℝ} (ht : 0 < t) (root : t^2 = n)
    (opt : Optimal n 2 [a]) :
    ∃ b ∈ twoSet n t, (∀ c ∈ twoSet n t, G b n t ≤ G c n t) ∧
      |mean [a] n-G b n t| ≤ 3/(4*n) := by
  have ha := twoSet_optimal ht.le root opt
  obtain ⟨b,hb,hg⟩ := Finset.exists_min_image (twoSet n t) (fun c => G c n t) ⟨a,ha⟩
  refine ⟨b,hb,hg,finite_min_error (f:=fun c => mean [c] n) (g:=fun c => G c n t)
    (E:=3/(4*(n:ℝ))) ha hb ?_ hg ?_⟩
  · intro c hc
    obtain ⟨h₁,h₂,_⟩ := mem_twoSet.mp hc
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast opt.2.2 [c] ⟨h₁,h₂,by change 1 ≤ c-1; omega⟩ rfl)
      (by positivity)
  · intro c hc
    obtain ⟨h₁,_,h₃⟩ := mem_twoSet.mp hc
    exact two_uniform (by exact_mod_cast (show 0 < c by omega)) ht root h₃

end Coins
