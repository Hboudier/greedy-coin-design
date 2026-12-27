import CoinProof.Expansion
import Mathlib.Data.Finset.Max

noncomputable section
namespace Coins

def shifted (cs : List ℕ) (n : ℕ) : ℝ := (total cs (n+1) : ℝ)/n

theorem shift_diff (cs : List ℕ) (n : ℕ) :
    shifted cs n = mean cs n + (greedy cs n : ℝ)/n := by
  simp [shifted,mean,total,add_div]

theorem greedy_zero (cs : List ℕ) : greedy cs 0 = 0 := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [greedy,ih]

theorem shifted_exists {n m : ℕ} (h : m+1 ≤ n) :
    ∃ cs, Valid cs n ∧ cs.length = m ∧
      ∀ ds, Valid ds n → ds.length = m → shifted cs n ≤ shifted ds n := by
  obtain ⟨w,hw,hl⟩ := feasible m n h
  have hm : w ∈ (systems m n).toFinset := by
    simpa only [List.mem_toFinset, systems_iff] using (show Valid w n ∧ w.length = m from ⟨hw,hl⟩)
  obtain ⟨cs,hcs,hmin⟩ := Finset.exists_min_image (systems m n).toFinset
    (fun cs => shifted cs n) ⟨w,hm⟩
  obtain ⟨hv,hlen⟩ := (systems_iff m n cs).mp (List.mem_toFinset.mp hcs)
  exact ⟨cs,hv,hlen,fun ds vd hd => hmin ds (List.mem_toFinset.mpr ((systems_iff m n ds).mpr ⟨vd,hd⟩))⟩

theorem square_endpoint {a : ℕ} (ha : 0 < a) :
    shifted [a] (a*a)-mean [a] (a*a) = 1/(a:ℝ) := by
  have hg : greedy [a] (a*a) = a := by
    change (a*a)/a+(a*a)%a = a
    simp [Nat.mul_div_cancel_left _ ha]
  rw [shift_diff,hg]
  have hap : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp <;> ring

theorem shift_le {cs : List ℕ} {m n : ℕ} {t : ℝ} (hm : 2 ≤ m)
    (ht : 1 ≤ t) (v : Valid cs n) (hl : cs.length = m)
    (root : t^(m+1) = n) (b : All (fun x => x ≤ 2*t) cs n) :
    shifted cs n ≤ mean cs n + 2*(m+1:ℝ)/t := by
  have hp : 0 < t := by linarith
  have hh : (greedy cs n : ℝ) ≤ ((m:ℝ)+1)*(2*t) := by
    cases cs with
    | nil => simp at hl; omega
    | cons a cs =>
      have hv := valid_up v.2.2 (Nat.sub_le a 1)
      have ha := vp hv
      have h₁ := greedy_bound hv (Nat.mod_lt n (show 0 < a by exact_mod_cast ha)) b.2
      have h₂ : (↑(n/a):ℝ) ≤ 2*t := by
        apply le_trans _ b.1
        rw [le_div_iff₀ ha]
        exact_mod_cast Nat.div_mul_le_self n a
      rw [← hl,List.length_cons,greedy]
      push_cast
      linarith
  have hn : t^2 ≤ n := by
    rw [← root]
    exact pow_le_pow_right₀ ht (by omega)
  rw [shift_diff]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (vp v) hp]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le, mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ 2*((m:ℝ)+1))]

def shiftedU (m : ℕ) := U m + 2*(m+1:ℝ)
def shiftedWidth (m : ℕ) := 32*errK m + Real.sqrt (32*(shiftedU m+errK m))
def shiftedError (m : ℕ) := max (shiftedU m) (errK m*(shiftedWidth m+1))

theorem shifted_asymptotic {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (big : shiftedU m ≤ t) (root : t^(m+1) = n)
    (v : Valid cs n) (hl : cs.length = m)
    (opt : ∀ ds, Valid ds n → ds.length = m → shifted cs n ≤ shifted ds n) :
    spread t cs n ≤ shiftedWidth m ∧
    |shifted cs n-target m t (center m t)| ≤ shiftedError m/t := by
  have ht8 := (max_le_iff.mp ht).1
  obtain ⟨hb,hf⟩ := max_le_iff.mp (max_le_iff.mp ht).2
  have ht1 : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  obtain ⟨ds,_,ho⟩ := exists_optimal n (m+1) (by omega) hn
  have len : ds.length = m := Nat.succ.inj ho.2.1
  have h₁ := direct_upper hm ht8 hb root ho
  have h₂ := shift_le hm ht1 ho.1 len root ((optimal_band hm hn ht root ho).imp
    fun _ hx => hx.2.1)
  have hu : shifted cs n ≤ target m t (center m t)+shiftedU m/t := by
    rw [shiftedU,add_div]
    linarith only [opt ds ho.1 len,h₁,h₂]
  have hmean : mean cs n ≤ shifted cs n := by
    rw [shift_diff]
    exact le_add_of_nonneg_right (by positivity)
  have hc : mean cs n ≤ (m+1:ℝ)*t/2 := by
    have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
    have h₃ : center m t ^ 2 / (2*m) ≤ 1/4 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < 2*m)]
      nlinarith [abs_le.mp (center_bound m t) |>.1,abs_le.mp (center_bound m t) |>.2]
    unfold target at hu
    linarith only [hu,hmean,h₃,hh,(div_le_one hp).mpr big]
  subst hl
  have b := initial_band ht1 v root hc hf
  obtain ⟨hz,hq⟩ := energy_bounds hp (by norm_num : (0:ℝ) ≤ 2) v
    (b.imp (fun _ hx => hx.2.1))
  have low := (direct_lower hp (spread_nn t cs n) v b root hm).trans hmean
  have hK : 0 ≤ errK cs.length := by unfold errK; positivity
  have hU : 0 ≤ shiftedU cs.length := by unfold shiftedU U; positivity
  exact window_conclusion t (spread t cs n) (energy t cs n) (errK cs.length)
    (shiftedU cs.length) (shifted cs n) (target cs.length t (center cs.length t)) hp hK hU hz
    (by linarith only [hq,mul_nonneg hp.le hz]) low hu


/-- Denomination growth for every optimizer of the shifted average. -/
theorem shifted_growth {cs : List ℕ} {m n : ℕ} {t : ℝ}
    (hm : 2 ≤ m) (hn : m+1 ≤ n) (ht : threshold m ≤ t)
    (big : shiftedU m ≤ t) (hwide : 2*shiftedWidth m ≤ t) (root : t^(m+1) = n)
    (v : Valid cs n) (hl : cs.length = m)
    (opt : ∀ ds, Valid ds n → ds.length = m → shifted cs n ≤ shifted ds n)
    (i j : ℕ) (h : i+j+1 = m) :
    |((cs[i]'(by omega)):ℝ)-t^(j+1)| ≤
      (2^(j+1)-1)*shiftedWidth m*t^j := by
  have hw := (shifted_asymptotic hm hn ht big root v hl opt).1
  have hp : 0 < t := by linarith [(max_le_iff.mp ht).1]
  have hb : All (Band t (shiftedWidth m)) cs n := (spread_le.mp hw).imp fun x hx => by
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact ⟨by linarith only [hl,hwide],by linarith only [hu,hwide,hp],hx⟩
  exact coin_growth hp ((spread_nn t cs n).trans hw) v hb i j (by omega)

end Coins

