import CoinProof.NestedRealization
import CoinProof.DepthExchange

namespace Coins
open Finset

/-- Build a column from a prescribed row of digits and a final remainder.
The digit index is zero-based, so position zero multiplies c (j-1). -/
def suffixAmount (c q : ℕ → ℕ) (j depth R i : ℕ) :=
  R + ∑ r ∈ Ico i depth, q r*c (j-r-1)

theorem suffix_step (c q : ℕ → ℕ) (j depth R i : ℕ) (hi : i < depth) :
    suffixAmount c q j depth R i =
      suffixAmount c q j depth R (i+1) + q i*c (j-i-1) := by
  unfold suffixAmount
  rw [sum_eq_sum_Ico_succ_bot hi]
  omega

theorem assembled_remainders (c q : ℕ → ℕ) (j depth R : ℕ)
    (build : c j=suffixAmount c q j depth R 0)
    (room : ∀ i < depth, suffixAmount c q j depth R (i+1) < c (j-i-1))
    (i : ℕ) (hi : i ≤ depth) :
    passedAmount c j i=suffixAmount c q j depth R i := by
  induction i with
  | zero => exact build
  | succ i ih =>
    rw [passedAmount,ih (by omega),suffix_step _ _ _ _ _ i hi,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (room i hi)]

theorem assembled_digits (c q : ℕ → ℕ) (j depth R : ℕ)
    (build : c j=suffixAmount c q j depth R 0)
    (room : ∀ i < depth, suffixAmount c q j depth R (i+1) < c (j-i-1)) :
    passedAmount c j depth=R ∧
      ∀ i < depth, prescribedDigits c j (i+1)=(q i:ℝ) := by
  have H := assembled_remainders c q j depth R build room
  constructor
  · rw [H depth le_rfl]
    simp [suffixAmount]
  intro i hi
  have h := room i hi
  unfold prescribedDigits
  rw [Nat.add_sub_cancel,H i hi.le,suffix_step _ _ _ _ _ i hi,show j-(i+1)=j-i-1 by omega,
    Nat.add_mul_div_right _ _ (by omega : 0 < c (j-i-1)),Nat.div_eq_of_lt h,zero_add]

theorem nested_remainder_choice {a b : ℕ} {φ ψ : ℝ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (lo : ((a:ℝ)+1)/2 < (b:ℝ)*φ) (hi : (b:ℝ)*φ+((a:ℝ)+1)/2 < b) :
    ∃ R : ℕ, R < b ∧ |(R:ℝ)/b-φ| ≤ ((a:ℝ)+1)/(2*b) ∧
      ∃ z : ℤ, |(R:ℝ)/a-ψ-z| ≤ 1/(2*a) := by
  obtain ⟨n,_,_,h,z,hz⟩ := nested_round_step (q := 2) (φ := ψ) ha hb le_rfl lo hi
  refine ⟨n%b,Nat.mod_lt _ (by exact_mod_cast hb),h,z,?_⟩
  unfold frac at hz
  rw [show ((n%b:ℕ):ℝ)/b*((b:ℝ)/a)=((n%b:ℕ):ℝ)/a by field_simp] at hz
  exact hz

theorem digit_room (c q : ℕ → ℕ) {j depth R : ℕ}
    (hR : R < c (j-depth))
    (hslots : ∀ i, 0 < i → i < depth → (q i+1)*c (j-i-1) ≤ c (j-i)) :
    ∀ i < depth, suffixAmount c q j depth R (i+1) < c (j-i-1) := by
  suffices H : ∀ n : ℕ, ∀ i < depth, depth-i ≤ n →
      suffixAmount c q j depth R (i+1) < c (j-i-1) from
    fun i hi => H depth i hi (by omega)
  intro n
  induction n with
  | zero => intro i hi h; omega
  | succ n ih =>
    intro i hi h
    by_cases hlast : i+1=depth
    · rw [hlast,show j-i-1=j-depth by omega]
      simpa [suffixAmount] using hR
    have H₁ := ih (i+1) (by omega) (by omega)
    have H₂ := hslots (i+1) (by omega) (by omega)
    rw [add_mul,one_mul] at H₂
    rw [suffix_step _ _ _ _ _ (i+1) (by omega),show j-i-1=j-(i+1) by omega]
    omega

theorem nested_column_realization (c q : ℕ → ℕ) {j d : ℕ} (hj : d+2 ≤ j) (hd : 1 ≤ d)
    (hc : ∀ i, 0 < (c i:ℝ)) (hq : 2 ≤ q 0)
    (hslots : ∀ i, 0 < i → i < d+1 → (q i+1)*c (j-i-1) ≤ c (j-i))
    (φ ψ : ℝ)
    (lo : ((c (j-d-2):ℝ)+1)/2 < c (j-d-1)*φ)
    (hi : c (j-d-1)*φ+((c (j-d-2):ℝ)+1)/2 < c (j-d-1)) :
    ∃ n : ℕ, c (j-1) < n ∧
      let C := Function.update c j n
      (∀ i < d+1, prescribedDigits C j (i+1)=(q i:ℝ)) ∧
      |(passedAmount C j (d+1):ℝ)/c (j-d-1)-φ| ≤
        ((c (j-d-2):ℝ)+1)/(2*c (j-d-1)) ∧
      ∃ z : ℤ, |(passedAmount C j (d+1):ℝ)/c (j-d-2)-ψ-z| ≤ 1/(2*c (j-d-2)) := by
  obtain ⟨R,hR,close,phase⟩ := nested_remainder_choice (ψ := ψ) (hc _) (hc _) lo hi
  let n := suffixAmount c q j (d+1) R 0
  let C := Function.update c j n
  have eq (i : ℕ) (hi : i < j) : C i=c i := Function.update_of_ne hi.ne _ _
  have hn : c (j-1) < n := by
    have hpos : 0 < c (j-1) := by exact_mod_cast hc (j-1)
    unfold n
    rw [suffix_step _ _ _ _ _ 0 (by omega),Nat.sub_zero]
    have := Nat.mul_le_mul_right (c (j-1)) hq
    omega
  have build : C j=suffixAmount C q j (d+1) R 0 := by
    rw [show C j=n by simp [C]]
    unfold n suffixAmount
    congr 1
    apply sum_congr rfl
    intro i _
    rw [eq _ (by omega)]
  have room := digit_room C q (j := j) (depth := d+1) (R := R)
    (by rw [eq _ (by omega),show j-(d+1)=j-d-1 by omega]; exact hR)
    (fun i h h' => by rw [eq _ (by omega),eq _ (by omega)]; exact hslots i h h')
  obtain ⟨res,digits⟩ := assembled_digits C q j (d+1) R build room
  refine ⟨n,hn,digits,?_⟩
  dsimp only
  rw [res]
  exact ⟨close,phase⟩

/-- Later coin choices do not affect any earlier division. -/
theorem passed_prefix_eq {c C : ℕ → ℕ} {j : ℕ} (h : ∀ i ≤ j, C i=c i) (r : ℕ) :
    passedAmount C j r=passedAmount c j r := by
  induction r with
  | zero => exact h j le_rfl
  | succ r ih => rw [passedAmount,passedAmount,ih,h _ (by omega)]

def RealizedColumn (c : ℕ → ℕ) (d j : ℕ) (q : ℕ → ℕ) (φ ψ : ℝ) : Prop :=
  c (j-1) < c j ∧
  (∀ i < d+1, prescribedDigits c j (i+1)=(q i:ℝ)) ∧
  |(passedAmount c j (d+1):ℝ)/c (j-d-1)-φ| ≤
    ((c (j-d-2):ℝ)+1)/(2*c (j-d-1)) ∧
  ∃ z : ℤ, |(passedAmount c j (d+1):ℝ)/c (j-d-2)-ψ-z| ≤ 1/(2*c (j-d-2))

theorem realized_column_prefix {c C : ℕ → ℕ} {d j : ℕ} {q : ℕ → ℕ} {φ ψ : ℝ}
    (h : ∀ i ≤ j, C i=c i) (r : RealizedColumn c d j q φ ψ) :
    RealizedColumn C d j q φ ψ := by
  unfold RealizedColumn prescribedDigits at *
  simp only [passed_prefix_eq h,h j le_rfl,h (j-1) (by omega),
    h (j-d-1) (by omega),h (j-d-2) (by omega),h _ (Nat.sub_le j _)]
  exact r

/-- All free columns, with each denominator computed from the previously
chosen integers. The final endpoint is intentionally left out. -/
theorem free_nested_columns (d m : ℕ) (hd : 1 ≤ d) (base : ℕ → ℕ)
    (hc : ∀ i, 0 < (base i:ℝ)) (q : ℕ → ℕ → ℕ) (φ ψ : ℕ → ℝ)
    (hq : ∀ j, d+2 ≤ j → j ≤ d+1+m → 2 ≤ q j 0)
    (room : ∀ j, d+2 ≤ j → j ≤ d+1+m → ∀ c : ℕ → ℕ, (∀ i, 0 < (c i:ℝ)) →
      (∀ i ≤ d+1, c i=base i) →
      (∀ i, d+2 ≤ i → i < j → RealizedColumn c d i (q i) (φ i) (ψ i)) →
      (∀ i, 0 < i → i < d+1 → (q j i+1)*c (j-i-1) ≤ c (j-i)) ∧
      ((c (j-d-2):ℝ)+1)/2 < c (j-d-1)*φ j ∧
      c (j-d-1)*φ j+((c (j-d-2):ℝ)+1)/2 < c (j-d-1)) :
    ∃ c : ℕ → ℕ, (∀ i, 0 < (c i:ℝ)) ∧ (∀ i ≤ d+1, c i=base i) ∧
      ∀ i, d+2 ≤ i → i ≤ d+1+m → RealizedColumn c d i (q i) (φ i) (ψ i) := by
  induction m with
  | zero => exact ⟨base,hc,fun _ _ => rfl,fun _ _ _ => by omega⟩
  | succ m ih =>
    obtain ⟨c,pos,fixed,prev⟩ := ih (fun j hj h => hq j hj (by omega))
      (fun j hj h => room j hj (by omega))
    let j := d+1+(m+1)
    have hj : d+2 ≤ j := by unfold j; omega
    obtain ⟨slots,lo,hi⟩ := room j hj le_rfl c pos fixed (fun i h h' => prev i h (by unfold j at h'; omega))
    obtain ⟨n,hn,digits,cl,ph⟩ := nested_column_realization c (q j) hj hd pos
      (hq j hj le_rfl) slots (φ j) (ψ j) lo hi
    let C := Function.update c j n
    have H (i : ℕ) (hi : i < j) : C i=c i := Function.update_of_ne hi.ne _ _
    have E : C j=n := Function.update_self _ _ _
    refine ⟨C,?_,fun i h => (H i (by omega)).trans (fixed i h),?_⟩
    · intro i
      by_cases h : i=j
      · subst i; rw [E]; exact_mod_cast (show 0<n by omega)
      · simpa only [C,Function.update_of_ne h] using pos i
    · intro i h hi'
      by_cases e : i=j
      · subst i
        refine ⟨by rw [E,H _ (by omega)]; exact hn,digits,?_,?_⟩
        · rw [H _ (by omega),H _ (by omega)]; exact cl
        · rw [H _ (by omega)]; exact ph
      · have lt : i < j := by unfold j at *; omega
        exact realized_column_prefix (fun k hk => H k (by omega))
          (prev i h (by unfold j at lt; omega))

end Coins
