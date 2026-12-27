import CoinProof.DepthAssembly

noncomputable section
namespace Coins
open Finset

/-- Provisional fraction before the last digit has been certified.
Subtraction is over the reals so an excessive digit cannot be hidden
by truncation of natural subtraction. -/
def provisionalPhase (c q : ℕ → ℕ) (j d : ℕ) :=
  ((c j:ℝ)-suffixAmount c q j (d+1) 0 0)/c (j-d-1)

theorem forced_column_digits (c q : ℕ → ℕ) {j d : ℕ}
    (hc : ∀ i, 0 < (c i:ℝ)) (hq : 2 ≤ q 0)
    (slots : ∀ i, 0 < i → i < d+1 → (q i+1)*c (j-i-1) ≤ c (j-i))
    {A L φ r e : ℝ} (hr : 2 ≤ r) (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4)
    (mass : |provisionalPhase c q j d+(r-1)*φ-(A-L)| ≤ e) (small : e < 1/8) :
    c (j-1) < c j ∧ (∀ i < d+1, prescribedDigits c j (i+1)=(q i:ℝ)) ∧
    (passedAmount c j (d+1):ℝ)/c (j-d-1)=provisionalPhase c q j d ∧
    0 < provisionalPhase c q j d ∧ provisionalPhase c q j d < 1 := by
  obtain ⟨hl,hu⟩ := forced_remainder hr hφ test mass small
  let S := suffixAmount c q j (d+1) 0 0
  let R := c j-S
  have H := hc (j-d-1)
  have low : (S:ℝ) < c j := by
    have := (lt_div_iff₀ H).mp hl
    unfold provisionalPhase at hl
    change 0*c (j-d-1) < (c j:ℝ)-S at this
    linarith
  have le : S ≤ c j := by exact_mod_cast low.le
  have eq : (R:ℝ)=(c j:ℝ)-S := Nat.cast_sub le
  have bound : R < c (j-(d+1)) := by
    have := (div_lt_iff₀ H).mp hu
    change (c j:ℝ)-S < 1*c (j-d-1) at this
    rw [show j-(d+1)=j-d-1 by omega]
    exact_mod_cast (show (R:ℝ) < c (j-d-1) by linarith)
  have build : c j=suffixAmount c q j (d+1) R 0 := by
    have e₁ : suffixAmount c q j (d+1) R 0 = R+S := by simp [S,suffixAmount]
    rw [e₁,Nat.sub_add_cancel le]
  obtain ⟨res,digits⟩ := assembled_digits c q j (d+1) R build (digit_room c q bound slots)
  refine ⟨?_,digits,?_,hl,hu⟩
  · have hpos : 0 < c (j-1) := by exact_mod_cast hc (j-1)
    rw [build,suffix_step _ _ _ _ _ 0 (by omega),Nat.sub_zero]
    have := Nat.mul_le_mul_right (c (j-1)) hq
    omega
  · rw [res,eq]; rfl

theorem increasing_rows_valid (c : ℕ → ℕ) (h₀ : c 0=1) (k : ℕ)
    (inc : ∀ i < k+1, c i < c (i+1)) :
    Valid (rowCoins c k) (c (k+1)) := by
  suffices H : ∀ m ≤ k, ∀ n : ℕ, c m ≤ n → Valid (rowCoins c m) n from
    H k le_rfl _ (inc k (by omega)).le
  intro m hm
  induction m with
  | zero =>
    intro n hn
    rw [rowCoins,Valid]
    omega
  | succ m ih =>
    intro n hn
    have h := inc m (by omega)
    have hpos : 1 ≤ c m := by
      have hmono : ∀ i ≤ m, 1 ≤ c i := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih => exact (ih (by omega)).trans (inc i (by omega)).le
      exact hmono m le_rfl
    exact ⟨by omega,hn,ih (by omega) _ (by omega)⟩

/-- Finish any realized prefix by imposing N. The earlier division
certificates survive the update. Only the provisional phase is used in
the mass test, so validity of the closing digit is a conclusion. -/
theorem finish_realized_prefix (c : ℕ → ℕ) {d k N : ℕ} (hk : d+3 ≤ k)
    (h₀ : c 0=1) (hc : ∀ i, 0 < (c i:ℝ)) (hN : 0 < N)
    (inc : ∀ i ≤ d, c i < c (i+1))
    (q : ℕ → ℕ → ℕ) (ψ : ℕ → ℝ) {A L φ r e : ℝ}
    (free : ∀ j, d+2 ≤ j → j < k → RealizedColumn c d j (q j) φ (ψ j))
    (hq : 2 ≤ q k 0)
    (slots : ∀ i, 0 < i → i < d+1 → (q k i+1)*c (k-i-1) ≤ c (k-i))
    (hr : 2 ≤ r) (hφ : φ=(A-L)/r) (test : |A-r/2-L| ≤ 3/4)
    (mass : |provisionalPhase (Function.update c k N) (q k) k d+(r-1)*φ-(A-L)| ≤ e)
    (small : e < 1/8) :
    let C := Function.update c k N
    Valid (rowCoins C (k-1)) N ∧ (rowCoins C (k-1)).length+1=k ∧
    (∀ j, d+2 ≤ j → j < k → RealizedColumn C d j (q j) φ (ψ j)) ∧
    (∀ i < d+1, prescribedDigits C k (i+1)=(q k i:ℝ)) ∧
    actualPhase C k (k-d-1)=provisionalPhase C (q k) k d ∧
    0 < actualPhase C k (k-d-1) ∧ actualPhase C k (k-d-1) < 1 := by
  let C := Function.update c k N
  have H (i : ℕ) (hi : i < k) : C i=c i := Function.update_of_ne hi.ne _ _
  have E : C k=N := Function.update_self _ _ _
  have hC : ∀ i, 0 < (C i:ℝ) := by
    intro i
    by_cases h : i=k
    · subst i; rw [E]; exact_mod_cast hN
    · simpa only [C,Function.update_of_ne h] using hc i
  have hs : ∀ i, 0 < i → i < d+1 → (q k i+1)*C (k-i-1) ≤ C (k-i) := by
    intro i h hi
    rw [H _ (by omega),H _ (by omega)]
    exact slots i h hi
  obtain ⟨last,digits,phase,lo,hi⟩ :=
    forced_column_digits C (q k) hC hq hs hr hφ test mass small
  have base : C 0=1 := (H 0 (by omega)).trans h₀
  have real (j : ℕ) (hj : d+2 ≤ j) (hj' : j < k) :=
    realized_column_prefix (C := C) (fun i (h : i ≤ j) => H i (by omega)) (free j hj hj')
  have increasing (i : ℕ) (hi : i < k-1+1) : C i < C (i+1) := by
    by_cases m : i ≤ d
    · rw [H _ (by omega),H _ (by omega)]
      exact inc i m
    by_cases n : i+1=k
    · rw [n,show i=k-1 by omega]; exact last
    · exact (real (i+1) (by omega) (by omega)).1
  have valid := increasing_rows_valid C base (k-1) increasing
  rw [show k-1+1=k by omega,E] at valid
  have eq : actualPhase C k (k-d-1)=provisionalPhase C (q k) k d := by
    rw [actual_phase_remainder C base k _ (by omega),show k-(k-d-1)=d+1 by omega]
    exact phase
  exact ⟨valid,by rw [row_coins_length]; omega,real,digits,eq,eq.symm ▸ lo,eq.symm ▸ hi⟩

/-- The first new digit multiplies the unit coin. Its column is integral
without adjustment, and its terminal fraction is exactly zero. -/
theorem first_integral_column (c q : ℕ → ℕ) (d : ℕ) (h₀ : c 0=1)
    (hc : 0 < c d) (hq : 2 ≤ q 0)
    (slots : ∀ i, 0 < i → i < d+1 → (q i+1)*c (d+1-i-1) ≤ c (d+1-i)) :
    ∃ C : ℕ → ℕ, (∀ i ≤ d, C i=c i) ∧ c d < C (d+1) ∧
      (∀ i < d+1, prescribedDigits C (d+1) (i+1)=(q i:ℝ)) ∧
      passedAmount C (d+1) (d+1)=0 := by
  let n := suffixAmount c q (d+1) (d+1) 0 0
  let C := Function.update c (d+1) n
  have H (i : ℕ) (hi : i ≤ d) : C i=c i := Function.update_of_ne (by omega) _ _
  have E : C (d+1)=n := Function.update_self _ _ _
  have hn : c d < n := by
    unfold n
    rw [suffix_step _ _ _ _ _ 0 (by omega),Nat.sub_zero,Nat.add_sub_cancel]
    have := Nat.mul_le_mul_right (c d) hq
    omega
  have build : C (d+1)=suffixAmount C q (d+1) (d+1) 0 0 := by
    rw [E]
    unfold n suffixAmount
    congr 1
    apply sum_congr rfl
    intro i _
    rw [H _ (by omega)]
  have room := digit_room C q (j := d+1) (depth := d+1) (R := 0)
    (by rw [Nat.sub_self,H 0 (by omega),h₀]; omega)
    (fun i h h' => by rw [H _ (by omega),H _ (by omega)]; exact slots i h h')
  obtain ⟨res,digits⟩ := assembled_digits C q (d+1) (d+1) 0 build room
  exact ⟨C,H,hn.trans_eq E.symm,digits,res⟩

end Coins
