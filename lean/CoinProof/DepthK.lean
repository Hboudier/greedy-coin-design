import CoinProof.DepthCoefficient

noncomputable section
namespace Coins
open Asymptotics Filter

/-- Coin, local ratio, and retained correction at the indicated lag.
Absent lags use a zero coin and contribute nothing. -/
structure LagData where
  coin : ℝ
  ratio : ℝ
  lower : ℝ

def lagData : ℕ → List ℕ → ℕ → List ℝ → LagData
  | 0, [], a, _ => ⟨a,a,0⟩
  | 0, b::_, a, es => ⟨a,(a:ℝ)/b,es.headD 0⟩
  | _+1, [], _, _ => ⟨0,0,0⟩
  | r+1, b::cs, _, es => lagData r cs b es.tail

theorem layer_term_factorization (r : ℕ) (cs : List ℕ) (a L : ℕ) (es : List ℝ) :
    let data := lagData r cs a es
    let u := layerPhase r cs a L
    layerTerm r cs a L es = -data.coin*((data.ratio-1)*P u/2+u*data.lower) := by
  induction r generalizing cs a L es with
  | zero =>
    cases cs with
    | nil => simp [lagData,layerPhase,layerTerm]; ring
    | cons b cs => rfl
  | succ r ih =>
    cases cs with
    | nil => simp [lagData,layerTerm]
    | cons b cs => exact ih cs b (L%a) es.tail

def smoothKTerm (A B E u H y : ℝ) := -A*P u/2-B*u*E+H*P y/2

def priorPhase (d : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | b::cs, a => layerPhase d cs b a

/-- Exact conversion of the centered list coefficient to the manuscript
expression. A is T(α-1), B is β and H is the leading weight times h₁. -/
theorem column_K_formula (d : ℕ) {T : ℝ} (ht : 0 < T) (cs : List ℕ) (a n : ℕ) :
    let data := lagData d cs a (rowCorrections d cs a)
    let B := T^(d+1)*data.coin/n
    let A := T*(B*((data.ratio-1)/T)-1)
    columnK d T cs a n = smoothKTerm A B data.lower (layerPhase d cs a n)
      (T*a/n*frac a n) (priorPhase d cs a) := by
  have he : phaseHalf d cs a = P (priorPhase d cs a)/2 := by
    cases cs <;> simp [phaseHalf,priorPhase,P]
  dsimp only
  unfold columnK smoothKTerm
  rw [he,firstLayer,phaseHalf,layer_term_factorization,pow_succ]
  by_cases hn : (n:ℝ)=0
  · rw [hn]; simp; ring
  · field_simp
    ring


/-- Uniform boundedness and a common modulus on paired inputs. -/
structure ClosePair {α : Type*} (l : Filter α) (δ f g : α → ℝ) : Prop where
  left : f =O[l] fun _ => (1:ℝ)
  right : g =O[l] fun _ => (1:ℝ)
  diff : (fun z => f z-g z) =O[l] δ

variable {α : Type*} {l : Filter α} {δ f g u v : α → ℝ}

theorem ClosePair.mul (a : ClosePair l δ f g) (b : ClosePair l δ u v) :
    ClosePair l δ (fun z => f z*u z) (fun z => g z*v z) := by
  refine ⟨by simpa only [one_mul] using a.left.mul b.left,
    by simpa only [one_mul] using a.right.mul b.right,?_⟩
  have h := a.diff.mul b.left
  have k := a.right.mul b.diff
  simp only [one_mul,mul_one] at h k
  convert h.add k using 1
  funext z
  ring

theorem ClosePair.phase (a : ClosePair l δ f g) :
    ClosePair l δ (fun z => P (f z)) (fun z => P (g z)) := by
  have h := isBigO_const_const (1:ℝ) (one_ne_zero : (1:ℝ) ≠ 0) l
  have hc : ClosePair l δ (fun z => 1-f z) (fun z => 1-g z) := by
    refine ⟨h.sub a.left,h.sub a.right,?_⟩
    convert a.diff.neg_left using 1
    funext z
    ring
  exact a.mul hc

theorem smooth_K_variation {A A' B B' E E' H H' y y' : α → ℝ}
    (ha : ClosePair l δ A A') (hb : ClosePair l δ B B') (he : ClosePair l δ E E')
    (hu : ClosePair l δ u v) (hh : ClosePair l δ H H') (hy : ClosePair l δ y y') :
    (fun z => smoothKTerm (A z) (B z) (E z) (u z) (H z) (y z) -
      smoothKTerm (A' z) (B' z) (E' z) (v z) (H' z) (y' z)) =O[l] δ := by
  have h₁ := (ha.mul hu.phase).diff.const_mul_left (-1/2:ℝ)
  have h₂ := ((hb.mul hu).mul he).diff
  have h₃ := (hh.mul hy.phase).diff.const_mul_left (1/2:ℝ)
  convert (h₁.sub h₂).add h₃ using 1
  funext z
  unfold smoothKTerm
  ring

end Coins
