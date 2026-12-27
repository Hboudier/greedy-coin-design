import CoinProof.PaperClaims
import CoinProof.UniformSeries

noncomputable section
namespace Coins

/-- Literal signed coefficients in terms of the two phase differences.
R, r and u are the current ratio and its two predecessors. -/
def printedColumn (t R r u f B D : ℝ) : Series3 :=
  ⟨-P f/2, -(r-R-1)*P f/2-B/2,
    (R-t)*(r-R-1)*P f/2-((u-t)-1-(r-t)-(R-t))*B/2-D/2⟩

theorem column_constant (t : ℝ) (cs : List ℕ) (a n L : ℕ) :
    (columnSeries t cs a n L).c = -P (frac a L)/2 := by
  cases cs <;> rfl

theorem column_first (t : ℝ) (a n L : ℕ) :
    columnSeries t [] a n L =
      printedColumn t ((n:ℝ)/a) a 0 (frac a L) 0 0 := by
  simp only [columnSeries,raiseSeries,printedColumn]
  congr 1 <;> ring

def phaseDiff (d a L : ℕ) := P (frac d (L%a))-frac a L*P (frac d a)

def phaseBracket (f r : ℝ) := periodicP (f*r)-f*periodicP r

theorem phase_difference_periodic {d a : ℕ} (hd : (0:ℝ) < d) (ha : (0:ℝ) < a) (L : ℕ) :
    phaseDiff d a L = phaseBracket (frac a L) ((a:ℝ)/d) := by
  unfold phaseDiff phaseBracket periodicP
  rw [nested_phase hd ha,frac_periodic hd]
  rfl

theorem deep_difference_periodic {e d a : ℕ} (he : (0:ℝ) < e) (hd : (0:ℝ) < d)
    (ha : (0:ℝ) < a) (L : ℕ) :
    phaseDiff e d (L%a)-frac a L*phaseDiff e d a =
    phaseBracket (Int.fract (frac a L*((a:ℝ)/d))) ((d:ℝ)/e) -
      frac a L*phaseBracket (frac d a) ((d:ℝ)/e) := by
  rw [phase_difference_periodic he hd,phase_difference_periodic he hd,nested_phase hd ha]
  rfl

theorem column_second (t : ℝ) (d a n L : ℕ) :
    columnSeries t [d] a n L =
      printedColumn t ((n:ℝ)/a) ((a:ℝ)/d) d (frac a L) (phaseDiff d a L) 0 := by
  simp only [columnSeries,raiseSeries,combine,printedColumn,phaseDiff]
  congr 1 <;> ring

theorem column_subsequent (t : ℝ) (cs : List ℕ) (e d a n L : ℕ) :
    columnSeries t (d::e::cs) a n L =
      printedColumn t ((n:ℝ)/a) ((a:ℝ)/d) ((d:ℝ)/e) (frac a L) (phaseDiff d a L)
        (phaseDiff e d (L%a)-frac a L*phaseDiff e d a) := by
  simp only [columnSeries,raiseSeries,combine,column_constant,printedColumn,phaseDiff]
  congr 1 <;> ring

def ratioWindow (m n : ℕ) (t : ℝ) : Finset (List ℕ) := by
  classical
  exact (systems m n).toFinset.filter fun cs => spread t cs n ≤ width m

/-- The window is exactly the spread constraint in the paper. Once
t ≥ 2M, no additional ratio restriction is needed in the definition. -/
theorem variational_optimum (fourth : Bool) {m n : ℕ} {a : List ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (wide : 2*width m ≤ t) (root : t^(m+1) = n) (opt : Optimal n (m+1) a) :
    ∃ b ∈ ratioWindow m n t,
      (∀ c ∈ ratioWindow m n t, objective fourth t b n ≤ objective fourth t c n) ∧
      |mean a n-objective fourth t b n| ≤ precisionBound fourth t (width m) m ∧
      objective fourth t a n ≤ objective fourth t b n+2*precisionBound fourth t (width m) m := by
  classical
  have hw := (oscillation hm hn ht root opt).1
  have hd := (spread_nn t a n).trans hw
  have hp : 1 ≤ t := by linarith [(max_le_iff.mp ht).1]
  have la : a.length = m := Nat.succ.inj opt.2.1
  have ha : a ∈ ratioWindow m n t := by
    rw [ratioWindow,Finset.mem_filter,List.mem_toFinset,systems_iff]
    exact ⟨⟨opt.1,la⟩,hw⟩
  have win : ∀ c ∈ ratioWindow m n t, Valid c n ∧ c.length = m ∧ All (Band t (width m)) c n := by
    intro c hc
    rw [ratioWindow,Finset.mem_filter,List.mem_toFinset,systems_iff] at hc
    refine ⟨hc.1.1,hc.1.2,(spread_le.mp hc.2).imp ?_⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    exact ⟨by linarith,by linarith,hx⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image (ratioWindow m n t)
    (fun c => objective fourth t c n) ⟨a,ha⟩
  have h := uniform_minimum_bound fourth m hp hd root _ a b ha hb opt win hmin
  have he := uniform_objective_bound fourth hp hd opt.1 (win a ha).2.2 (by rw [la]; exact root)
  rw [la] at he
  refine ⟨b,hb,hmin,h,?_⟩
  linarith only [(abs_le.mp h).2,(abs_le.mp he).1]

end Coins
