import CoinProof.Model

noncomputable section
namespace Coins

theorem suffix_total_bound {cs : List ℕ} {a r : ℕ} (v : Valid cs a)
    {M : ℝ} (h : All (fun x => x ≤ M) cs a)
    (j : ℕ) (hj : r+j ≤ a) :
    (total cs (r+j):ℝ) - total cs r ≤ j*((cs.length+1:ℝ)*M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,total]
    push_cast
    linarith only [ih (by omega), greedy_bound v (by omega : r+j < a) h]

theorem discrepancy {cs : List ℕ} {a r : ℕ} (v : Valid cs a)
    {b : ℝ} (h : All (fun x => x ≤ b) cs a) (hr : r ≤ a) :
    |(total cs r : ℝ) - r*mean cs a| ≤ (a:ℝ)*((cs.length+1:ℝ)*b)/4 := by
  let M := (cs.length+1:ℝ)*b
  let W := (total cs r:ℝ)
  let V := (total cs a:ℝ)-W
  have ha := vp v
  have h₁ : W ≤ r*M := total_bound v h r hr
  have h₂ : V ≤ ((a:ℝ)-r)*M := by
    have H := suffix_total_bound (r:=r) v h (a-r) (by omega)
    rw [Nat.add_sub_of_le hr, Nat.cast_sub hr] at H
    exact H
  have hW : 0 ≤ W := by unfold W; positivity
  have hV : 0 ≤ V := by
    unfold V W
    exact sub_nonneg.mpr (by exact_mod_cast monotone_total cs hr)
  have hrr : (r:ℝ) ≤ a := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hb : 0 ≤ M := by
    by_contra! hneg
    have H := total_bound v h a le_rfl
    have hpos : (0:ℝ) ≤ total cs a := by positivity
    linarith only [H,hpos,mul_neg_of_pos_of_neg ha hneg]
  have hid : ((total cs r:ℝ)-r*mean cs a)*(a:ℝ) = (a-r)*W-r*V := by
    unfold mean W V
    field_simp
    <;> ring
  apply (mul_le_mul_right ha).mp
  rw [← abs_of_pos ha, ← abs_mul, hid, abs_le, abs_of_pos ha]
  change -(↑a*M/4*↑a) ≤ _ ∧ _ ≤ ↑a*M/4*↑a
  have hquad : (a-r)*(r:ℝ)*M ≤ (a:ℝ)^2*M/4 := by
    nlinarith only [mul_nonneg (sq_nonneg ((a:ℝ)-2*r)) hb]
  have hupper := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hrr)
  have hlower := mul_le_mul_of_nonneg_left h₂ hr0
  constructor <;> nlinarith only [hquad,hupper,hlower,mul_nonneg hr0 hV,
    mul_nonneg (sub_nonneg.mpr hrr) hW]

theorem J_sharp {cs : List ℕ} {a : ℕ} (v : Valid cs a)
    {b : ℝ} (h : All (fun x => x ≤ b) cs a) (L : ℕ) :
    |J cs a L| ≤ (a:ℝ)*(1/8+(cs.length+1:ℝ)*b/4) := by
  have ha := vp v
  have hr := Nat.mod_lt L (show 0 < a by exact_mod_cast ha)
  have hD := discrepancy v h hr.le
  let r : ℝ := ↑(L%a)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ a := by unfold r; exact_mod_cast hr.le
  have hh : |r*(a-r)/(2*a)| ≤ (a:ℝ)/8 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hr1)) (by positivity) : 0 ≤ r*(↑a-r)/(2*↑a)),
      div_le_iff₀ (by positivity : 0 < 2*(a:ℝ))]
    nlinarith only [sq_nonneg ((a:ℝ)-2*r)]
  change |r*(↑a-r)/(2*↑a)+(total cs (L%a):ℝ)-r*mean cs a| ≤ _
  rw [add_sub_assoc]
  apply (abs_add_le _ _).trans
  linarith only [hh,hD]


private theorem layer_sharp_aux {cs : List ℕ} {a n : ℕ} {d μ t D L : ℝ} {R : ℕ → ℝ}
    (ht : 0 < t) (ha : 0 < (a:ℝ)) (hn : 0 < (n:ℝ)) (hd : 0 < d)
    (b₁ : Band t D ((n:ℝ)/a)) (b₂ : Band t D ((a:ℝ)/d))
    (e : ∀ j : ℕ, (total cs j:ℝ) = (j:ℝ)^2/(2*d)-j/2+j*μ+R j)
    (hR : ∀ j, |R j| ≤ (a:ℝ)*L) :
    |correction cs a n + P (frac a n)/2| * t ≤ D/2+1/4+4*L := by
  obtain ⟨hl,hu⟩ := frac_mem ha n
  have hp : |P (frac a n)| ≤ 1/4 := by
    rw [P,abs_of_nonneg (mul_nonneg hl (by linarith))]
    nlinarith only [sq_nonneg (frac a n-1/2)]
  have he : |(n:ℝ)/a-a/d+1| ≤ 2*D+1 := by
    obtain ⟨hl₁,hu₁⟩ := abs_le.mp b₁.2.2
    obtain ⟨hl₂,hu₂⟩ := abs_le.mp b₂.2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : |(R (n%a) - frac a n * R a)/a| ≤ 2*L := by
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hl]
    linarith only [hR (n%a),hR a,mul_le_of_le_one_left (abs_nonneg (R a)) hu.le]
  have h₁ := congrArg abs (layer_eq ha hn hd e)
  rw [abs_mul,abs_of_pos (div_pos hn ha)] at h₁
  have h₂ := (le_of_eq h₁).trans (abs_add_le _ _)
  rw [abs_div,abs_mul,abs_two] at h₂
  have h₃ := mul_le_mul_of_nonneg_left b₁.1 (abs_nonneg (correction cs a n + P (frac a n)/2))
  have h₄ := mul_le_mul he hp (abs_nonneg _) (by linarith [abs_nonneg ((n:ℝ)/a-a/d+1)])
  linarith only [h₂,h₃,h₄,hr]

theorem layer_sharp {cs : List ℕ} {a n : ℕ} {t D : ℝ} (ht : 0 < t)
    (v : Valid (a::cs) n) (b : All (Band t D) (a::cs) n) :
    |correction cs a n + P (frac a n)/2| * t ≤ D/2+3/4+4*(cs.length:ℝ) := by
  have hv := valid_up v.2.2 (Nat.sub_le a 1)
  have ha := vp hv
  cases cs with
  | nil =>
    have h := layer_sharp_aux (R:=fun _ => 0) (μ:=0) (L:=0) ht ha (vp v)
      (by norm_num : (0:ℝ)<1) b.1 (by simpa using b.2)
      (fun j => by rw [unit_total]; linarith [tri_real j]) (by simp)
    simp only [List.length_nil,Nat.cast_zero]
    linarith only [h]
  | cons d cs =>
    have vd := valid_up hv.2.2 (Nat.sub_le d 1)
    have hd := vp vd
    have hR (L : ℕ) : |J cs d L| ≤ (a:ℝ)*(1/8+((d::cs).length:ℝ)) := by
      have hh := J_sharp vd (b.2.2.imp (fun _ hx => hx.2.1)) L
      have hda : (d:ℝ) ≤ a := by exact_mod_cast hv.2.1
      have hdt : (d:ℝ)*t ≤ 2*a := by
        have h := (le_div_iff₀ hd).mp b.2.1.1
        linarith only [h]
      have hcast : ((d::cs).length:ℝ) = (cs.length:ℝ)+1 := by simp
      rw [hcast]
      linarith only [hh,hda,mul_le_mul_of_nonneg_right hdt
        (show 0 ≤ (cs.length:ℝ)+1 by positivity)]
    have h := layer_sharp_aux ht ha (vp v) hd b.1 b.2.1
      (fun L => nested_prefix cs d L (by exact_mod_cast hd)) hR
    linarith only [h]

end Coins
