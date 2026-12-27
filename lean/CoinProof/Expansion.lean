import CoinProof.Oscillation

noncomputable section
namespace Coins

/-- Linear term in the product of consecutive ratios, with a uniform quadratic remainder. -/
theorem product_linear {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n) :
    |(n:ℝ)-t^(cs.length+1)-(ratioSum cs n - (cs.length+1:ℝ)*t)*t^cs.length| * t
      ≤ 2^(cs.length+1)*D^2*t^cs.length := by
  induction cs generalizing n with
  | nil =>
    simp only [List.length_nil,zero_add,pow_one,pow_zero,mul_one,one_mul,
      Nat.cast_zero,ratioSum,sub_self,abs_zero,zero_mul]
    positivity
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    let x := (n:ℝ)/a
    let T := t^(cs.length+1)
    let e := (a:ℝ)-T-(ratioSum cs a-(cs.length+1:ℝ)*t)*t^cs.length
    have hh : x*a = n := by unfold x; field_simp
    rw [List.length_cons,ratioSum,Nat.cast_add,Nat.cast_one]
    have he : (n:ℝ)-t^(cs.length+1+1)-(x+ratioSum cs a-
        (cs.length+1+1:ℝ)*t)*t^(cs.length+1) =
        (x-t)*(a-T)+e*t := by
      unfold e T
      rw [pow_succ t (cs.length+1),pow_succ t cs.length]
      linarith only [hh]
    rw [he]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht.le).trans
    rw [abs_mul,abs_mul,abs_of_pos ht]
    have h₁ := mul_le_mul (show |x-t| ≤ D from b.1.2.2)
      (product_growth ht hd hv b.2) (abs_nonneg _) hd
    have h₂ : |e| * t ≤ 2^(cs.length+1)*D^2*t^cs.length := ih hv b.2
    rw [pow_succ (2:ℝ) (cs.length+1),pow_succ t cs.length]
    apply (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) ht.le).trans
    linarith only [show 0 ≤ D^2*t^cs.length*t by positivity]

/-- The sum of ratio deviations up to the paper's coin with index k-i. -/
def prefixShift (cs : List ℕ) (i : ℕ) (t : ℝ) : ℝ :=
  ratioSum (cs.drop (i+1)) (cs[i]?.getD 1) - (↑(cs.length-i):ℝ)*t

theorem coin_linear {cs : List ℕ} {n : ℕ} {t D : ℝ} (ht : 0 < t)
    (hd : 0 ≤ D) (v : Valid cs n) (b : All (Band t D) cs n)
    (i j : ℕ) (h : i+j+1 = cs.length) :
    |((cs[i]'(by omega)):ℝ)-t^(j+1)-prefixShift cs i t*t^j| * t ≤
      2^(j+1)*D^2*t^j := by
  induction cs generalizing n i with
  | nil => simp at h
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    simp only [List.length_cons] at h
    cases i with
    | zero =>
      have e : j = cs.length := by omega
      subst j
      simpa [prefixShift] using product_linear ht hd hv b.2
    | succ i =>
      simpa [prefixShift] using ih hv b.2 i (by omega)

theorem optimal_band {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (root : t^(m+1) = n) (opt : Optimal n (m+1) cs) :
    All (Band t (width m)) cs n := by
  have hw := (oscillation hm hn ht root opt).1
  have ht1 : 1 ≤ t := by linarith [(max_le_iff.mp ht).1]
  have hc := (uniform_optimum (by omega) hn ht1 root opt).2
  have hf := (max_le_iff.mp (max_le_iff.mp ht).2).2
  have hlen : cs.length = m := Nat.succ.inj opt.2.1
  subst hlen
  push_cast at hc
  have b := initial_band ht1 opt.1 root hc hf
  exact b.imp fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans hw⟩

theorem optimal_linear {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (root : t^(m+1) = n) (opt : Optimal n (m+1) cs)
    (i j : ℕ) (h : i+j+1 = m) :
    |((cs[i]'(by have := opt.2.1; omega)):ℝ)-t^(j+1)-prefixShift cs i t*t^j| * t ≤
      2^(j+1)*width m^2*t^j := by
  have hp : 0 < t := by linarith [(max_le_iff.mp ht).1]
  have hw := (oscillation hm hn ht root opt).1
  have hl := opt.2.1
  exact coin_linear hp ((spread_nn t cs n).trans hw) opt.1 (optimal_band hm hn ht root opt)
    i j (by omega)

theorem largest_linear {cs : List ℕ} {m n a : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (root : t^(m+1) = n) (opt : Optimal n (m+1) (a::cs)) :
    |(a:ℝ)-t^m+((n:ℝ)/a-t)*t^cs.length| * t ≤
      (2^m+2*(m+1:ℝ))*width m^2*t^cs.length := by
  have hp : 0 < t := by linarith [(max_le_iff.mp ht).1]
  have hw := (oscillation hm hn ht root opt).1
  have b := optimal_band hm hn ht root opt
  have hv := valid_up opt.1.2.2 (Nat.sub_le a 1)
  have he := product_linear hp ((spread_nn t (a::cs) n).trans hw) hv b.2
  have hl : (a::cs).length = m := Nat.succ.inj opt.2.1
  have hc : cs.length+1 = m := hl
  have h₁ := energy_upper hp opt.1 b
  have h₂ := (energy_bounds hp (by norm_num : (0:ℝ) ≤ 2) opt.1
    (b.imp fun _ hx => hx.2.1)).1
  have hz := root_energy hp opt.1 (by rw [hl,root] : t^((a::cs).length+1) = n)
  rw [ratioSum,List.length_cons] at hz
  push_cast at hz
  rw [hl] at h₁
  rw [hc] at he
  have e : (a:ℝ)-t^m+((n:ℝ)/a-t)*t^cs.length =
      ((a:ℝ)-t^m-(ratioSum cs a-(cs.length+1:ℝ)*t)*t^cs.length) +
      energy t (a::cs) n * t^cs.length := by rw [hz]; ring
  rw [e]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le).trans
  rw [abs_mul,abs_of_nonneg h₂,abs_of_pos (pow_pos hp _)]
  rw [← mul_div_assoc,le_div_iff₀ hp] at h₁
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (pow_pos hp cs.length).le]

end Coins
