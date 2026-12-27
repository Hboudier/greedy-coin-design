import CoinProof.TwoPhase
import CoinProof.Density
import Mathlib.Topology.Bases

noncomputable section
namespace Coins
open Finset
open Filter

/-- Distance to the nearest integer, represented using the rounding function. -/
def intDistance (x : ℝ) : ℝ := |x-round x|

theorem intDistance_spec (x : ℝ) :
    (∃ z : ℤ, intDistance x = |x-z|) ∧ ∀ z : ℤ, intDistance x ≤ |x-z| :=
  ⟨⟨round x,rfl⟩,round_le x⟩

/-- A bound for the phase sum in any coset, including the case of one phase. -/
theorem periodic_phase_bound {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) (s : ℝ)
    (coset : ∃ z : ℤ, ∑ i, u i = s+z) :
    ∑ i, periodicP (u i) ≤ (m:ℝ)/4-intDistance (s-m/2)^2/m := by
  let f := fun i => Int.fract (u i)
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨z,hz⟩ := coset
  have he : (∑ i, f i) - m/2 = s-m/2 - (↑((∑ i, ⌊u i⌋)-z):ℝ) := by
    unfold f
    simp only [Int.fract,sum_sub_distrib,Int.cast_sub,Int.cast_sum,hz]
    ring
  have hr := (intDistance_spec (s-m/2)).2 ((∑ i, ⌊u i⌋)-z)
  rw [← he] at hr
  have hround := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hround
  exact phase_bound f ((∑ i, f i)/m) (intDistance (s-m/2)) hmp (by field_simp) hround

/-- Taking all phase arguments equal attains the upper bound. -/
theorem periodic_phase_attain {m : ℕ} (hm : 0 < m) (s : ℝ) :
    ∃ θ : ℝ, (∃ z : ℤ, (m:ℝ)*θ = s+z) ∧
      (m:ℝ)*periodicP θ = m/4-intDistance (s-m/2)^2/m ∧
      (2 ≤ m → |Int.fract θ-1/2| ≤ 1/(2*m)) := by
  let x := s-(m:ℝ)/2
  let d := x-round x
  let θ := 1/2+d/m
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hl,hu⟩ := abs_le.mp (abs_sub_round x)
  have h₁ : -(1/2) ≤ d/m := (le_div_iff₀ hmp).mpr (by change -(1/2)*m ≤ d; linarith only [hm1,hl])
  have h₂ : d/m ≤ 1/2 := (div_le_iff₀ hmp).mpr (by change d ≤ 1/2*m; linarith only [hm1,hu])
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := ⟨by unfold θ; linarith only [h₁],by unfold θ; linarith only [h₂]⟩
  have hp : periodicP θ = P θ := by
    rcases lt_or_eq_of_le hθ.2 with he | he
    · unfold periodicP
      rw [Int.fract_eq_self.mpr ⟨hθ.1,he⟩]
    · rw [he]
      norm_num [periodicP,P,Int.fract]
  refine ⟨θ,⟨-round x,?_⟩,?_,?_⟩
  · rw [Int.cast_neg]
    dsimp [θ,d,x]
    field_simp
    <;> ring
  · rw [hp]
    change (m:ℝ)*P θ = m/4-|d|^2/m
    rw [sq_abs]
    unfold P θ
    field_simp
    <;> ring
  · intro hm2
    have hm2r : (2:ℝ) ≤ m := by exact_mod_cast hm2
    have hlt : θ < 1 := by
      have hh : d/m < 1/2 := (div_lt_iff₀ hmp).mpr (by change d < 1/2*m; linarith only [hu,hm2r])
      unfold θ
      linarith only [hh]
    rw [Int.fract_eq_self.mpr ⟨hθ.1,hlt⟩,show θ-1/2=d/m by unfold θ; ring,
      abs_div,abs_of_pos hmp]
    calc
      |d|/m ≤ (1/2)/m := div_le_div_of_nonneg_right (abs_sub_round x) hmp.le
      _ = 1/(2*m) := by ring

theorem paper_window : width 2 = 864 + Real.sqrt 222048 := by
  norm_num [width,errK,U]

/-- Every integer remains at least 1/2-o(1) from some arbitrarily large roots. -/
theorem localization_sharp {m : ℕ} (hm : 2 ≤ m) (l : ℕ) (hl : 1 ≤ l) :
    ∃ (n : ℕ) (t : ℝ), t^(m+1) = n ∧ (l:ℝ)+1/2 ≤ t ∧
      ∀ a : ℕ, 1/2-1/((l:ℝ)+1/2) ≤ |(a:ℝ)-t| := by
  let y := (l:ℝ)+1/2
  have hlr : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hy : 1 ≤ y := by unfold y; linarith only [hlr]
  obtain ⟨n,t,hr,ht,he⟩ := near_root hm hy
  refine ⟨n,t,hr,ht,fun a => ?_⟩
  have ht' : |t-y| ≤ 1/y := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht),le_div_iff₀ (by linarith : 0 < y)]
    exact he
  have hh : 1/2 ≤ |(a:ℝ)-y| := by
    rcases le_or_gt a l with ha|ha
    · have h : (a:ℝ) ≤ l := by exact_mod_cast ha
      unfold y
      linarith only [h,neg_le_abs ((a:ℝ)-((l:ℝ)+1/2))]
    · have h : (↑(l+1):ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h
      unfold y
      linarith only [h,le_abs_self ((a:ℝ)-((l:ℝ)+1/2))]
  linarith only [hh,ht',abs_sub_le (a:ℝ) t y]


/-- The neighborhood characterization gives strictly increasing subsequences
of the canonical sequence indexed by N = i + k. -/
theorem accumulates_iff_subsequence {m : ℕ} (s : ℝ)
    (t : ℕ → ℝ) (cs : ℕ → List ℕ)
    (ht : ∀ i, 1 ≤ t i) (root : ∀ i, t i^(m+1) = ((i+m+1:ℕ):ℝ))
    (opt : ∀ i, Optimal (i+m+1) (m+1) (cs i)) :
    Accumulates m s ↔ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j => saving m (t (ψ j)) (cs (ψ j)) (ψ j+m+1)) atTop (nhds s) := by
  let f := fun i : ℕ => saving m (t i) (cs i) (i+m+1)
  constructor
  · intro h
    apply TopologicalSpace.FirstCountableTopology.tendsto_subseq (u:=f)
    rw [mapClusterPt_iff_frequently]
    intro S hS
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hS
    rw [frequently_atTop]
    intro i
    obtain ⟨n,y,ds,hn,_,hy,he,ho,hs⟩ := h ε hε (i+m+1)
    let j := n-(m+1)
    have hj : j+m+1 = n := by unfold j; omega
    refine ⟨j,by unfold j; omega,hsub ?_⟩
    have hpow : t j^(m+1) = y^(m+1) := by rw [he,root,hj]
    have hroot : t j = y := by
      rcases lt_trichotomy (t j) y with hh | hh | hh
      · have := pow_lt_pow_left₀ hh (by linarith [ht j]) (by omega : m+1 ≠ 0)
        linarith only [hpow,this]
      · exact hh
      · have := pow_lt_pow_left₀ hh (by linarith [hy]) (by omega : m+1 ≠ 0)
        linarith only [hpow,this]
    have hop := opt j
    rw [hj] at hop
    have htotal := le_antisymm (hop.2.2 _ ho.1 ho.2.1) (ho.2.2 _ hop.1 hop.2.1)
    rw [Metric.mem_ball, Real.dist_eq]
    change |saving m (t j) (cs j) (j+m+1)-s| < ε
    rw [hj,hroot,saving,mean,htotal]
    exact hs
  · rintro ⟨ψ,hψ,hlim⟩ ε hε L
    have htail := hψ.tendsto_atTop.eventually (eventually_ge_atTop L)
    have hnear := Metric.tendsto_nhds.mp hlim ε hε
    obtain ⟨j,hj,hj'⟩ := (htail.and hnear).exists
    rw [Real.dist_eq] at hj'
    exact ⟨ψ j+m+1,t (ψ j),cs (ψ j),by omega,by omega,ht _,root _,opt _,hj'⟩

theorem subsequential_limits {m : ℕ} (hm : 2 ≤ m) (s : ℝ)
    (t : ℕ → ℝ) (cs : ℕ → List ℕ)
    (ht : ∀ i, 1 ≤ t i) (root : ∀ i, t i^(m+1) = ((i+m+1:ℕ):ℝ))
    (opt : ∀ i, Optimal (i+m+1) (m+1) (cs i)) :
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j => saving m (t (ψ j)) (cs (ψ j)) (ψ j+m+1)) atTop (nhds s)) ↔
      peak m - 1/(8*m) ≤ s ∧ s ≤ peak m :=
  (accumulates_iff_subsequence s t cs ht root opt).symm.trans (cluster_iff hm s)


/-- The arithmetic identity relating the two forms of the nested phase. -/
theorem nested_phase {n a b : ℕ} (ha : (0:ℝ) < a) (hb : (0:ℝ) < b) :
    Int.fract (frac b n * ((b:ℝ)/a)) = (↑((n%b)%a):ℝ)/a := by
  rw [show frac b n * ((b:ℝ)/a) = (↑(n%b):ℝ)/a by unfold frac; field_simp]
  exact frac_periodic ha _

def ratioSquaredDeviation (t : ℝ) : List ℕ → ℕ → ℝ
  | [], n => ((n:ℝ)-t)^2
  | a::cs, n => ((n:ℝ)/a-t)^2+ratioSquaredDeviation t cs a

theorem quadratic_localization {cs : List ℕ} {n : ℕ} {t : ℝ}
    (ht : 0 < t) (v : Valid cs n) (root : t^(cs.length+1) = n)
    (b : All (fun x => x ≤ 2*t) cs n) :
    ratioSquaredDeviation t cs n ≤ 8*t*(ratioSum cs n-(cs.length+1:ℝ)*t) := by
  rw [← root_energy ht v root]
  clear root
  have step (x : ℝ) (hx : 0 < x) (hb : x ≤ 2*t) :
      (x-t)^2 ≤ 8*t*gap t x := by
    obtain ⟨hl,hu,_⟩ := gap_bounds ht hx
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hb,ht]) hl)
  induction cs generalizing n with
  | nil => exact step n (vp v) b
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    rw [ratioSquaredDeviation,energy]
    linarith only [step _ (div_pos (vp v) (vp hv)) b.1, ih hv b.2]


/-- The uniform leading regime is exactly k/log N → 0. -/
theorem logarithmic_regime (N k : ℕ → ℕ) (t : ℕ → ℝ)
    (hk : ∀ i, 1 ≤ k i) (ht : ∀ i, 1 < t i)
    (root : ∀ i, t i ^ k i = N i) :
    Tendsto t atTop atTop ↔
      Tendsto (fun i => (k i:ℝ)/Real.log (N i)) atTop (nhds 0) := by
  have he (i : ℕ) : (k i:ℝ)/Real.log (N i) = (Real.log (t i))⁻¹ := by
    rw [← root,Real.log_pow]
    have hK : 0 < (k i:ℝ) := by exact_mod_cast (show 0 < k i by have := hk i; omega)
    have hT := Real.log_pos (ht i)
    field_simp
  simp_rw [he]
  constructor
  · intro h
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp h)
  · intro h
    have H : Tendsto (fun i => (Real.log (t i))⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [nhdsWithin,tendsto_inf]
      refine ⟨h,tendsto_principal.mpr (Eventually.of_forall fun i => ?_)⟩
      exact inv_pos.mpr (Real.log_pos (ht i))
    have L : Tendsto (fun i => Real.log (t i)) atTop atTop := by
      simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp H
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [L.eventually (eventually_ge_atTop (Real.log (max 1 b)))] with i hi
    have hb : (0:ℝ) < max 1 b := zero_lt_one.trans_le (le_max_left _ _)
    exact (le_max_right _ _).trans ((Real.log_le_log_iff hb (by linarith [ht i])).mp hi)

end Coins
