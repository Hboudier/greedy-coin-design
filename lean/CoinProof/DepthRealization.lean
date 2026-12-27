import CoinProof.DepthClosure

noncomputable section
namespace Coins
open Asymptotics Filter Topology Finset

/-- All free columns, with the original endpoint already installed.
Nothing about the validity of the last column is assumed. -/
structure PreparedRow (c C : ℕ → ℕ) (d k : ℕ) (q : ℕ → ℕ → ℕ)
    (T D φ : ℝ) (ψ : ℕ → ℝ) : Prop extends TrialRow c C d k q where
  padded : ∀ i, k ≤ i → C i=c i
  inc : ∀ i ≤ d, C i < C (i+1)
  realized : ∀ j, d+2 ≤ j → j < k → RealizedColumn C d j (q j) φ (ψ j)
  close : ∀ j, d+2 ≤ j → j < k → |actualPhase C j (j-d-1)-φ| ≤ 1/(T-D-1)
  deep : ∀ j, d+3 ≤ j → j < k → ∃ z : ℤ,
    |actualPhase C j (j-d-1)*actualRatio C (j-d-1)-ψ j-z| ≤ 1/(T-D-1)
  top : 2 ≤ q k 0
  slots : ∀ i, 0 < i → i < d+1 → (q k i+1)*C (k-i-1) ≤ C (k-i)

private theorem free_at_endpoint {c : ℕ → ℕ} {T D δ M b : ℝ} (H : RatioBand c T D)
    {d k : ℕ} (hd : 1 ≤ d) (hk : d+3 ≤ k) (ht : 10+D ≤ T) (hD : 0 ≤ D)
    (margin : 2*D+3 ≤ δ*T) (newMargin : M+D+2 ≤ δ*T)
    (hb : b ≤ 1-δ) (q : ℕ → ℕ → ℕ)
    (old : ∀ j, d < j → j ≤ k → ∀ i < d, (q j i:ℝ)=prescribedDigits c j (i+1))
    (interior : ∀ j, d < j → j ≤ k → ∀ i, 0 < i → i < d →
      actualPhase c j (j-i) ≤ 1-δ)
    (near : ∀ j, d < j → j ≤ k → |(q j d:ℝ)-b*T| ≤ M)
    {r A L φ : ℝ} (hr : 2 ≤ r) (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4)
    (ψ : ℕ → ℝ) : ∃ C, PreparedRow c C d k q T D φ ψ := by
  obtain ⟨B,hB,fixed,_,inc,dig,_,free,cl,deep,top,slots⟩ :=
    tested_free_construction H hd hk ht hD margin newMargin hb q old interior near hr hφ test ψ
  let C i := if i < k then B i else c i
  have eq (i : ℕ) (hi : i < k) : C i=B i := if_pos hi
  have padded (i : ℕ) (hi : k ≤ i) : C i=c i := if_neg (not_lt.mpr hi)
  have ep : C k=c k := padded _ le_rfl
  have pos (i : ℕ) : 0 < (C i:ℝ) := by
    unfold C
    split
    · exact hB _
    · exact H.pos _
  have fix (i : ℕ) (hi : i ≤ d) := (eq i (by omega)).trans (fixed _ hi)
  have ph (j : ℕ) (hj : d+2 ≤ j) (hj' : j < k) :
      actualPhase C j (j-d-1)=actualPhase B j (j-d-1) := by
    rw [actual_phase_remainder C ((fix _ (Nat.zero_le _)).trans H.unit) _ _ (by omega),
      actual_phase_remainder B ((fixed _ (Nat.zero_le _)).trans H.unit) _ _ (by omega),
      passed_prefix_eq (fun i (hi : i ≤ j) => eq i (by omega)),eq _ (by omega)]
  refine ⟨C,⟨⟨pos,fix,ep,old,?_⟩,padded,?_,?_,?_,?_,top,?_⟩⟩
  · intro j hj hj' i hi
    rw [prescribedDigits,passed_prefix_eq (fun t (ht : t ≤ j) => eq t (by omega)),
      eq _ (by omega)]
    exact dig j hj hj' i hi
  · intro i hi
    rw [eq _ (by omega),eq _ (by omega)]
    exact inc i hi
  · intro j hj hj'
    exact realized_column_prefix (fun i (hi : i ≤ j) => eq i (by omega)) (free _ hj hj')
  · intro j hj hj'
    rw [ph j hj hj']; exact cl j hj hj'
  · intro j hj hj'
    rw [ph j (by omega) hj',actualRatio,eq _ (by omega),eq _ (by omega)]
    exact deep j hj hj'
  · intro i hi hi'
    rw [eq _ (by omega),eq _ (by omega)]
    exact slots i hi hi'

/-- The diagonal b and nominal A are computed before choosing a new row. -/
def searchCenter (c : ℕ → ℕ) (d k : ℕ) (T : ℝ) :=
  diagonalCenter (diagonalResidual d k (actualCoefficients c d T⁻¹) T⁻¹ (actualActive c d))

def searchMass (c : ℕ → ℕ) (d k : ℕ) (T : ℝ) :=
  diagonalMass c d k T⁻¹ (searchCenter c d k T)

def searchPhase (c : ℕ → ℕ) (d k : ℕ) (T : ℝ) (q : ℕ → ℕ → ℕ) :=
  (searchMass c d k T-rowSum q d k)/((k-(d+1):ℕ):ℝ)

/-- The input invariants of the realization step in the search. No
feasibility or analytic estimate for a competitor is part of the input. -/
structure TestedRow (c : ℕ → ℕ) (d k : ℕ) (T D δ M : ℝ) (q : ℕ → ℕ → ℕ) : Prop where
  band : RatioBand c T D
  mean : 2*δ*((k-d:ℕ):ℝ) ≤ activeTotal d k (actualActive c d) ∧
    activeTotal d k (actualActive c d) ≤ ((k-d:ℕ):ℝ)-2*δ*((k-d:ℕ):ℝ)
  interior : ∀ j, d < j → j ≤ k → ∀ i, 0 < i → i < d → actualPhase c j (j-i) ≤ 1-δ
  old : ∀ j, d < j → j ≤ k → ∀ i < d, (q j i:ℝ)=prescribedDigits c j (i+1)
  near : ∀ j, d < j → j ≤ k → |(q j d:ℝ)-searchCenter c d k T*T| ≤ M
  test : |searchMass c d k T-((k-(d+1):ℕ):ℝ)/2-rowSum q d k| ≤ 3/4

private theorem actual_active_bounded {α : Type*} (l : Filter α) (c : α → ℕ → ℕ)
    (T : α → ℝ) {D : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ᶠ z in l, RatioBand (c z) (T z) D) (j : ℕ) :
    (fun z => actualActive (c z) d j) =O[l] fun _ => (1:ℝ) := by
  apply IsBigO.of_bound 1
  filter_upwards [h] with z hz
  by_cases hj : j=0
  · simp [hj,actualActive,actualPhase,layerPhase,frac,hz.unit]
  have f := actual_phase_unit hz.unit hz.pos (show j-d < j by omega)
  simpa only [actualActive,Real.norm_eq_abs,abs_of_nonneg f.1,abs_one,one_mul] using f.2.le

private theorem prepared_valid {c C : ℕ → ℕ} {d k : ℕ} (hk : d+3 ≤ k)
    {q : ℕ → ℕ → ℕ} {T D φ : ℝ} {ψ : ℕ → ℝ} (H : PreparedRow c C d k q T D φ ψ)
    (h₀ : c 0=1) {r A L : ℝ} (hr : 2 ≤ r)
    (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4)
    (close : |provisionalPhase C (q k) k d-φ| < 1/8) :
    Valid (rowCoins C (k-1)) (c k) ∧
    (∀ j, d < j → j ≤ k → ∀ i ≤ d, prescribedDigits C j (i+1)=(q j i:ℝ)) ∧
    actualPhase C k (k-d-1)=provisionalPhase C (q k) k d := by
  have pos : 0 < r := by linarith
  have sum : r*φ=A-L := by rw [hφ]; field_simp
  have eq : provisionalPhase C (q k) k d+(r-1)*φ-(A-L)=provisionalPhase C (q k) k d-φ := by
    linarith only [sum]
  obtain ⟨last,dig,e,_,_⟩ := forced_column_digits C (q k) H.pos H.top H.slots hr hφ test
    (by rw [eq]) close
  have inc (i : ℕ) (hi : i < k-1+1) : C i < C (i+1) := by
    by_cases h : i ≤ d
    · exact H.inc i h
    by_cases h' : i+1=k
    · rw [h',show i=k-1 by omega]; exact last
    exact (H.realized (i+1) (by omega) (by omega)).1
  have hC := (H.fixed 0 (Nat.zero_le _)).trans h₀
  have hv := increasing_rows_valid C hC (k-1) inc
  rw [show k-1+1=k by omega,H.endpoint] at hv
  refine ⟨hv,?_,?_⟩
  · intro j hj hj' i hi
    rcases hj'.eq_or_lt with rfl|h
    · exact dig i (by omega)
    exact H.free j hj h i (by omega)
  · rw [actual_phase_remainder C hC _ _ (by omega),show k-(k-d-1)=d+1 by omega,e]

/-- Simultaneous integer realization at any retained depth. The competitors
use the original endpoint, every prescribed digit, arbitrary free deeper
targets and O(1/T) next-phase errors including the forced last phase. -/
theorem simultaneous_row_realization {α : Type*} (l : Filter α) {d k : ℕ}
    (hd : 1 ≤ d) (hk : d+3 ≤ k) (c : α → ℕ → ℕ) (q : α → ℕ → ℕ → ℕ)
    (T : α → ℝ) (ψ : α → ℕ → ℝ) {D δ M : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (hM : 0 ≤ M) (ht : Tendsto T l atTop)
    (input : ∀ᶠ z in l, TestedRow (c z) d k (T z) D δ M (q z)) :
    let φ z := searchPhase (c z) d k (T z) (q z)
    ∃ C : α → ℕ → ℕ,
      (∀ᶠ z in l, PreparedRow (c z) (C z) d k (q z) (T z) D (φ z) (ψ z) ∧
        Valid (rowCoins (C z) (k-1)) (c z k) ∧
        (∀ j, d < j → j ≤ k → ∀ i ≤ d, prescribedDigits (C z) j (i+1)=(q z j i:ℝ))) ∧
      ∀ j ∈ Ico (d+2) (k+1),
        (fun z => actualPhase (C z) j (j-d-1)-φ z) =O[l] fun z => (T z)⁻¹ := by
  let ε z := (T z)⁻¹
  let a z := actualCoefficients (c z) d (ε z)
  let b z := searchCenter (c z) d k (T z)
  let A z := searchMass (c z) d k (T z)
  let L z := rowSum (q z) d k
  let n : ℝ := ↑(k-d:ℕ)
  let r : ℝ := ↑(k-(d+1):ℕ)
  let φ z := searchPhase (c z) d k (T z) (q z)
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < k-d by omega)
  have hr : 2 ≤ r := by unfold r; exact_mod_cast (show 2 ≤ k-(d+1) by omega)
  have he : Tendsto ε l (nhds 0) := tendsto_inv_atTop_zero.comp ht
  have large := ht.eventually (eventually_ge_atTop (2*(D+10)))
  have band : ∀ᶠ z in l, 1 ≤ T z ∧ RatioBand (c z) (T z) D := by
    filter_upwards [input,large] with z h t
    exact ⟨by linarith,h.band⟩
  have nonzero : ∀ᶠ z in l, ε z ≠ 0 := by
    filter_upwards [large] with z t
    exact inv_ne_zero (show T z ≠ 0 by linarith)
  have ha := (band_interpolation_inputs l c T hd band).1
  obtain ⟨sign,_,res⟩ := diagonal_search_estimates l hd (show d < k by omega) ε a
    (fun z => actualActive (c z) d) he nonzero ha
    (actual_active_bounded l c T hd (input.mono fun _ h => h.band))
    (show 0 < 2*δ*n by positivity) (input.mono fun _ h => h.mean)
  have center : ∀ᶠ z in l, 0 ≤ b z ∧ b z ≤ 1-δ := by
    filter_upwards [sign] with z h
    have e : 2*δ*n/2 ≤ n*b z ∧ n*b z ≤ n-2*δ*n/2 := h.2.2
    constructor
    · apply nonneg_of_mul_nonneg_right _ hn
      exact (show 0 ≤ 2*δ*n/2 by positivity).trans e.1
    · exact (mul_le_mul_iff_right₀ hn).mp (by linarith only [e.2])
  have phase : ∀ᶠ z in l, 1/8 ≤ φ z ∧ φ z ≤ 7/8 := by
    filter_upwards [input] with z h
    exact tested_phase_margin hr rfl h.test
  have existsRow : ∀ᶠ z in l,
      ∃ B, PreparedRow (c z) B d k (q z) (T z) D (φ z) (ψ z) := by
    filter_upwards [input,large,center,ht.eventually (eventually_ge_atTop ((2*D+3)/δ)),
      ht.eventually (eventually_ge_atTop ((M+D+2)/δ))] with z h t u v w
    have v' := (div_le_iff₀ hδ).mp v
    have w' := (div_le_iff₀ hδ).mp w
    exact free_at_endpoint h.band hd hk (by linarith) hD (by linarith) (by linarith)
      u.2 (q z) h.old h.interior h.near hr rfl h.test (ψ z)
  classical
  let P (z : α) (B : ℕ → ℕ) := PreparedRow (c z) B d k (q z) (T z) D (φ z) (ψ z)
  let C z := if h : ∃ B, P z B then Classical.choose h else c z
  have ready : ∀ᶠ z in l, PreparedRow (c z) (C z) d k (q z) (T z) D (φ z) (ψ z) := by
    filter_upwards [existsRow] with z hz
    have h : ∃ B, P z B := hz
    rw [show C z=Classical.choose h from dif_pos h]
    exact Classical.choose_spec h
  have free (j : ℕ) (hj : j ∈ Ico (d+2) k) :
      (fun z => actualPhase (C z) j (j-d-1)-φ z) =O[l] ε := by
    apply IsBigO.of_bound 2
    filter_upwards [ready,large] with z h t
    have hp : 0 < T z := by linarith
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < ε z from inv_pos.mpr hp)]
    exact (h.close _ (mem_Ico.mp hj).1 (mem_Ico.mp hj).2).trans (by
      unfold ε
      rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith : 0 < T z-D-1) hp]
      linarith)
  have closing := closing_phase_estimate l hd hk c C q T b φ hD hM he
    (by filter_upwards [input,large] with z h t; exact ⟨by linarith,h.band⟩)
    (ready.mono fun _ h => h.toTrialRow) (center.mono fun _ h => ⟨h.1,by linarith [h.2]⟩)
    (phase.mono fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩)
    (input.mono fun _ h => h.near) free (by
      filter_upwards with z
      change A z=L z+r*((A z-L z)/r)
      rw [mul_div_cancel₀ _ (show r ≠ 0 by linarith)]
      ring) res
  have small : ∀ᶠ z in l, |provisionalPhase (C z) (q z k) k d-φ z| < 1/8 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
      (closing.trans_tendsto he).eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1/8))
  have valid := (ready.and (input.and small)).mono fun z h =>
    prepared_valid hk h.1 h.2.1.band.unit hr rfl h.2.1.test h.2.2
  refine ⟨C,(ready.and valid).mono (fun z h => ⟨h.1,h.2.1,h.2.2.1⟩),?_⟩
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  by_cases e : j=k
  · subst j
    apply closing.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [valid] with z h
    rw [h.2.2]
  · exact free j (mem_Ico.mpr ⟨lo,by omega⟩)

/-- The enlarged band for a realized competitor follows from the shared
leading digits, including the digit at the endpoint. -/
theorem realized_ratio_band {c C : ℕ → ℕ} {d k : ℕ} {q : ℕ → ℕ → ℕ}
    {T D φ : ℝ} {ψ : ℕ → ℝ} (hd : 1 ≤ d) (hk : d < k)
    (h : PreparedRow c C d k q T D φ ψ) (H : RatioBand c T D)
    (ht : 2*(D+2) ≤ T) (hD : 0 ≤ D)
    (last : prescribedDigits C k 1=(q k 0:ℝ)) : RatioBand C T (D+2) := by
  have base := (h.fixed _ (Nat.zero_le _)).trans H.unit
  refine ⟨base,h.pos,?_⟩
  intro j hj
  have same : prescribedDigits C j 1=prescribedDigits c j 1 := by
    rcases lt_trichotomy j k with t|t|t
    · exact trial_old_digits h.toTrialRow t le_rfl hd
    · subst j; exact last.trans (h.old k hk le_rfl 0 hd)
    · rw [prescribedDigits,prescribedDigits,show (1:ℕ)-1=0 by omega,passedAmount,
        passedAmount,h.padded j (by omega),h.padded _ (by omega)]
  have e := greedy_top_error H hj
  rw [← same] at e
  change |actualTop C j-T| ≤ D+1 at e
  have h₁ := abs_le.mp e
  have h₂ := actual_phase_unit base h.pos (show j-1 < j by omega)
  rw [actual_ratio_split C h.pos _ hj]
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem indexed_band_all {c : ℕ → ℕ} {T D : ℝ} (h : RatioBand c T D) (k : ℕ) :
    All (Band T D) (rowCoins c k) (c (k+1)) := by
  induction k with
  | zero => simpa [All,rowCoins,actualRatio,h.unit] using h.band 1 le_rfl
  | succ k ih => exact ⟨h.band (k+2) (by omega),ih⟩

end Coins
