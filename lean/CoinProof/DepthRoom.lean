import CoinProof.DepthBand
import CoinProof.DepthEndpoint

noncomputable section
namespace Coins
open Finset

/-- One set of size bounds for an entire prospective row, including the
closing column. Positions i in q are zero-based. -/
structure RowSpace (d k : ℕ) (R : ℝ) (q : ℕ → ℕ → ℕ) : Prop where
  large : 9 ≤ R
  top : ∀ j, d < j → j ≤ k → R ≤ (q j 0 : ℝ)
  lower : ∀ j, d < j → j ≤ k → ∀ i, 0 < i → i ≤ d → (q j i : ℝ)+1 ≤ R

/-- Earlier nonterminal phases and the diagonal target stay below 1-δ.
A bounded change in a next digit (in particular a unit transfer) still
leaves room for the entire following remainder. -/
theorem row_space_of_margin {c : ℕ → ℕ} {T D δ M b : ℝ} (H : RatioBand c T D)
    {d k : ℕ} (hd : 1 ≤ d) (ht : 10+D ≤ T) (hD : 0 ≤ D)
    (margin : 2*D+3 ≤ δ*T) (newMargin : M+D+2 ≤ δ*T)
    (hb : b ≤ 1-δ) (q : ℕ → ℕ → ℕ)
    (old : ∀ j, d < j → j ≤ k → ∀ i < d, (q j i:ℝ)=prescribedDigits c j (i+1))
    (interior : ∀ j, d < j → j ≤ k → ∀ i, 0 < i → i < d →
      actualPhase c j (j-i) ≤ 1-δ)
    (near : ∀ j, d < j → j ≤ k → |(q j d:ℝ)-b*T| ≤ M) :
    RowSpace d k (T-D-1) q := by
  have ht' : 0 ≤ T := by linarith
  refine ⟨by linarith,?_,?_⟩
  · intro j hj hk
    rw [old j hj hk 0 hd]
    linarith only [(abs_le.mp (greedy_top_error H (show 1 ≤ j by omega))).1]
  · intro j hj hk i hi hi'
    rcases hi'.eq_or_lt with rfl|hil
    · linarith only [newMargin,mul_le_mul_of_nonneg_right hb ht',(abs_le.mp (near j hj hk)).2]
    · rw [old j hj hk i hil]
      linarith only [margin,mul_le_mul_of_nonneg_left (interior j hj hk i hi hil) ht',
        (abs_le.mp (greedy_digit_center H hi (show i < j by omega))).2]

/-- The gap used in the phase sum test provides both rounding margins,
including when there are only two next fractions. -/
theorem tested_phase_margin {r A L φ : ℝ} (hr : 2 ≤ r)
    (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4) : 1/8 ≤ φ ∧ φ ≤ 7/8 := by
  have hp : 0 < r := by linarith
  rw [hφ,le_div_iff₀ hp,div_le_iff₀ hp]
  obtain ⟨hl,hu⟩ := abs_le.mp test
  constructor <;> linarith

private theorem top_gives_growth {c : ℕ → ℕ} {j : ℕ} {R : ℝ}
    (h : R ≤ prescribedDigits c j 1) :
    R*c (j-1) ≤ (c j:ℝ) := by
  have hn := Nat.div_mul_le_self (c j) (c (j-1))
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
  change ((c j/c (j-1) : ℕ):ℝ)*c (j-1) ≤ (c j:ℝ)
  exact_mod_cast hn

private theorem room_of_growth {c : ℕ → ℕ} {d k j : ℕ} {R : ℝ} {q : ℕ → ℕ → ℕ}
    (space : RowSpace d k R q) (hj : d < j) (hk : j ≤ k)
    (growth : ∀ m, 1 ≤ m → m < j → R*c (m-1) ≤ (c m:ℝ))
    (i : ℕ) (hi : 0 < i) (hi' : i < d+1) : (q j i+1)*c (j-i-1) ≤ c (j-i) := by
  have h := (mul_le_mul_of_nonneg_right (space.lower j hj hk i hi (by omega))
    (Nat.cast_nonneg (α := ℝ) (c (j-i-1)))).trans (growth (j-i) (by omega) (by omega))
  exact_mod_cast h

private theorem rounding_room {a b : ℕ} {R φ : ℝ} (ha : 0 < (a:ℝ))
    (hg : R*a ≤ (b:ℝ)) (hR : 9 ≤ R) (hφ : 1/8 ≤ φ ∧ φ ≤ 7/8) :
    ((a:ℝ)+1)/2 < b*φ ∧ b*φ+((a:ℝ)+1)/2 < b := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by exact_mod_cast ha)
  have h := mul_le_mul_of_nonneg_right hR ha.le
  have lo := mul_le_mul_of_nonneg_left hφ.1 (Nat.cast_nonneg b)
  have hi := mul_le_mul_of_nonneg_left hφ.2 (Nat.cast_nonneg b)
  constructor <;> linarith

private theorem top_large {R : ℝ} {a : ℕ} (hR : 9 ≤ R) (h : R ≤ (a:ℝ)) : 2 ≤ a := by
  exact_mod_cast (show (2:ℝ) ≤ a by linarith)

/-- The integral first column followed by all free columns. The nested
targets ψ are arbitrary. No room or growth hypothesis is imposed on the
partially constructed systems. The closing slots are included. -/
theorem realize_free_row {d k : ℕ} (hd : 1 ≤ d) (hk : d+3 ≤ k)
    {R φ : ℝ} {q : ℕ → ℕ → ℕ} (space : RowSpace d k R q)
    (c : ℕ → ℕ) (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ))
    (initial : ∀ j, 1 ≤ j → j ≤ d → R ≤ prescribedDigits c j 1)
    (hφ : 1/8 ≤ φ ∧ φ ≤ 7/8) (ψ : ℕ → ℝ) :
    ∃ C : ℕ → ℕ, (∀ i, 0 < (C i:ℝ)) ∧ (∀ i ≤ d, C i=c i) ∧
      (∀ j, 1 ≤ j → j < k → R*C (j-1) ≤ (C j:ℝ)) ∧
      (∀ i ≤ d, C i < C (i+1)) ∧
      (∀ i < d+1, prescribedDigits C (d+1) (i+1)=(q (d+1) i:ℝ)) ∧
      passedAmount C (d+1) (d+1)=0 ∧
      (∀ j, d+2 ≤ j → j < k → RealizedColumn C d j (q j) φ (ψ j)) ∧
      (∀ i, 0 < i → i < d+1 → (q k i+1)*C (k-i-1) ≤ C (k-i)) := by
  have first := first_integral_column c (q (d+1)) d h₀
    (by exact_mod_cast hc d) (top_large space.large (space.top _ (by omega) (by omega)))
    (room_of_growth space (by omega) (by omega)
      (fun j hj hj' => top_gives_growth (initial j hj (by omega))))
  obtain ⟨a,fix,inc,dig,res⟩ := first
  let base i := if i ≤ d+1 then a i else 1
  have basePos (i : ℕ) : 0 < (base i:ℝ) := by
    unfold base
    split
    · by_cases h : i ≤ d
      · rw [fix _ h]; exact hc _
      · rw [show i=d+1 by omega]
        exact_mod_cast (show 0 < a (d+1) by omega)
    · norm_num
  have growth (j : ℕ) (hj : j ≤ k) (C : ℕ → ℕ) (fixed : ∀ i ≤ d+1, C i=base i)
      (prev : ∀ i, d+2 ≤ i → i < j → RealizedColumn C d i (q i) φ (ψ i)) :
      ∀ m, 1 ≤ m → m < j → R*C (m-1) ≤ (C m:ℝ) := by
    intro m hm hm'
    apply top_gives_growth
    by_cases h : m ≤ d
    · have eq (i : ℕ) (hi : i ≤ m) : C i=c i := by
        rw [fixed i (by omega),show base i=a i from if_pos (by omega),fix i (by omega)]
      simpa only [prescribedDigits,passedAmount,eq m le_rfl,eq (m-1) (by omega)] using
        initial m hm h
    · have E : prescribedDigits C m (0+1)=(q m 0:ℝ) := by
        by_cases e : m=d+1
        · subst m
          have eq (i : ℕ) (hi : i ≤ d+1) : C i=a i := (fixed _ hi).trans (if_pos hi)
          simpa only [prescribedDigits,passedAmount,eq _ le_rfl,eq (d+1-1) (by omega)]
            using dig 0 (by omega)
        exact (prev m (by omega) hm').2.1 0 (by omega)
      exact (space.top m (by omega) (by omega)).trans_eq E.symm
  obtain ⟨C,hC,hfix,hprev⟩ := free_nested_columns d (k-(d+2)) hd base basePos q
    (fun _ => φ) ψ (fun j hj hj' => top_large space.large (space.top _ (by omega) (by omega)))
    (by
      intro j hj hj' C pos fixed prev
      have g := growth j (by omega) C fixed prev
      refine ⟨room_of_growth space (by omega) (by omega) g,?_⟩
      exact rounding_room (pos _) (g (j-d-1) (by omega) (by omega)) space.large hφ)
  have prev (j : ℕ) (hj : d+2 ≤ j) (hj' : j < k) := hprev j hj (by omega)
  have g := growth k le_rfl C hfix prev
  have eq (i : ℕ) (hi : i ≤ d+1) : C i=a i := (hfix _ hi).trans (if_pos hi)
  refine ⟨C,hC,fun i hi => (eq i (by omega)).trans (fix i hi),g,?_,?_,
    (passed_prefix_eq eq _).trans res,prev,room_of_growth space (by omega) le_rfl g⟩
  · intro i hi
    have h := g (i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h
    have hl := mul_lt_mul_of_pos_right (show 1 < R by linarith [space.large]) (hC i)
    rw [one_mul] at hl
    exact_mod_cast hl.trans_le h
  · intro i hi
    simpa only [prescribedDigits,passed_prefix_eq eq,eq (d+1-(i+1)) (by omega)] using dig i hi

/-- A free construction under the actual upper margins, with simultaneous
reciprocal error on the new phases and all adjustable deeper phases.
No digit inequalities on intermediate systems are assumed. -/
theorem tested_free_construction {c : ℕ → ℕ} {T D δ M b : ℝ} (H : RatioBand c T D)
    {d k : ℕ} (hd : 1 ≤ d) (hk : d+3 ≤ k) (ht : 10+D ≤ T) (hD : 0 ≤ D)
    (margin : 2*D+3 ≤ δ*T) (newMargin : M+D+2 ≤ δ*T)
    (hb : b ≤ 1-δ) (q : ℕ → ℕ → ℕ)
    (old : ∀ j, d < j → j ≤ k → ∀ i < d, (q j i:ℝ)=prescribedDigits c j (i+1))
    (interior : ∀ j, d < j → j ≤ k → ∀ i, 0 < i → i < d →
      actualPhase c j (j-i) ≤ 1-δ)
    (near : ∀ j, d < j → j ≤ k → |(q j d:ℝ)-b*T| ≤ M)
    {r A L φ : ℝ} (hr : 2 ≤ r) (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4)
    (ψ : ℕ → ℝ) :
    ∃ C : ℕ → ℕ, (∀ i, 0 < (C i:ℝ)) ∧ (∀ i ≤ d, C i=c i) ∧
      (∀ j, 1 ≤ j → j < k → (T-D-1)*C (j-1) ≤ (C j:ℝ)) ∧
      (∀ i ≤ d, C i < C (i+1)) ∧
      (∀ j, d < j → j < k → ∀ i < d+1, prescribedDigits C j (i+1)=(q j i:ℝ)) ∧
      passedAmount C (d+1) (d+1)=0 ∧
      (∀ j, d+2 ≤ j → j < k → RealizedColumn C d j (q j) φ (ψ j)) ∧
      (∀ j, d+2 ≤ j → j < k → |actualPhase C j (j-d-1)-φ| ≤ 1/(T-D-1)) ∧
      (∀ j, d+3 ≤ j → j < k → ∃ z : ℤ,
        |actualPhase C j (j-d-1)*actualRatio C (j-d-1)-ψ j-z| ≤ 1/(T-D-1)) ∧
      2 ≤ q k 0 ∧ (∀ i, 0 < i → i < d+1 → (q k i+1)*C (k-i-1) ≤ C (k-i)) := by
  have space := row_space_of_margin H hd ht hD margin newMargin hb q old interior near
  obtain ⟨C,pos,fixed,g,inc,dig,res,free,slots⟩ :=
    realize_free_row hd hk space c H.unit H.pos
      (fun j hj _ => by linarith only [(abs_le.mp (greedy_top_error H hj)).1])
      (tested_phase_margin hr hφ test) ψ
  have base : C 0=1 := (fixed _ (Nat.zero_le _)).trans H.unit
  have hR : 0 < T-D-1 := by linarith
  have one (i : ℕ) : (1:ℝ) ≤ C i := by
    exact_mod_cast (show 1 ≤ C i by exact_mod_cast pos i)
  have phase (j : ℕ) (hj : d+2 ≤ j) :
      actualPhase C j (j-d-1)=(passedAmount C j (d+1):ℝ)/C (j-d-1) := by
    rw [actual_phase_remainder C base j _ (by omega),show j-(j-d-1)=d+1 by omega]
  refine ⟨C,pos,fixed,g,inc,?_,res,free,?_,?_,
    top_large space.large (space.top _ (by omega) le_rfl),slots⟩
  · intro j hj hj'
    rcases (show d+1 ≤ j from hj).eq_or_lt with h|h
    · subst j; exact dig
    exact (free j h hj').2.1
  · intro j hj hj'
    rw [phase j hj]
    apply (free j hj hj').2.2.1.trans
    have hg := g (j-d-1) (by omega) (by omega)
    rw [show j-d-1-1=j-d-2 by omega] at hg
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (pos _)) hR]
    linarith only [hg,mul_le_mul_of_nonneg_right (one (j-d-2)) hR.le]
  · intro j hj hj'
    obtain ⟨z,hz⟩ := (free j (by omega) hj').2.2.2
    refine ⟨z,?_⟩
    rw [phase j (by omega),actualRatio,show j-d-1-1=j-d-2 by omega,
      div_mul_div_cancel₀ (pos _).ne']
    apply hz.trans
    have hg := g (j-d-2) (by omega) (by omega)
    have h := mul_le_mul_of_nonneg_left (one (j-d-2-1)) hR.le
    exact one_div_le_one_div_of_le hR (by linarith [pos (j-d-2)])

end Coins
