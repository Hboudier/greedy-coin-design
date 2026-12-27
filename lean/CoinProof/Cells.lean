import CoinProof.Uniform

namespace Coins

def Cell (n a b : ℕ) : Prop := 2 ≤ a ∧ a ≤ n ∧ 2 ≤ b ∧
  (b-1)*a ≤ n ∧ n < b*a

theorem cell_of {n a : ℕ} (ha : 2 ≤ a) (hn : a ≤ n) : Cell n a (n/a+1) := by
  have hp : 0 < a := by omega
  have hq : 1 ≤ n/a := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  refine ⟨ha,hn,by omega,by simpa using Nat.div_mul_le_self n a,?_⟩
  exact (Nat.div_lt_iff_lt_mul hp).mp (by omega)

def frame (n a b : ℤ) := n*(a+b-2)-(a*b-n)*(a+b-1)+(a*b-n)^2

theorem frame_eq {n a b : ℕ} (h : Cell n a b) :
    2*(total [a] n : ℤ) = frame n a b := by
  obtain ⟨ha,_,hb,hl,hu⟩ := h
  have hp : 0 < a := by omega
  have hq : (↑(n/a) : ℤ) = (b:ℤ)-1 := by
    have := (Nat.le_div_iff_mul_le hp).mpr hl
    have := (Nat.div_lt_iff_lt_mul hp).mpr hu
    omega
  have he : (n:ℤ) = (a:ℤ)*(n/a : ℕ)+(n%a : ℕ) := by
    exact_mod_cast (Nat.div_add_mod n a).symm
  have e := two_prefix a n hp
  apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by omega)
  rw [hq] at he
  rw [show (↑(n%a):ℤ) = (n:ℤ)-a*(b-1:ℤ) by linarith] at e
  unfold frame
  linarith only [e]

theorem cell_edge {n a b : ℕ} (h : Cell n a b) (opt : Optimal n 2 [a]) :
    b*(a-1) ≤ n := by
  by_contra! hgt
  have he := frame_eq h
  obtain ⟨ha,hn,hb,hl,hu⟩ := h
  have ha' : 3 ≤ a := by
    by_contra! hsmall
    have ha2 : a = 2 := by omega
    subst a
    simp at hgt
    omega
  have h' : Cell n (a-1) b :=
    ⟨by omega,by omega,hb,(Nat.mul_le_mul_left _ (Nat.sub_le a 1)).trans hl,hgt⟩
  have hv : Valid [a-1] n := by simp only [Valid]; omega
  have hc : (total [a] n : ℤ) ≤ total [a-1] n := by
    exact_mod_cast opt.2.2 [a-1] hv rfl
  have he' := frame_eq h'
  rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at he'
  have hg : (n:ℤ) < (b:ℤ)*(a-1:ℤ) := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ a)]
    exact_mod_cast hgt
  have hp := mul_pos (show (0:ℤ) < (b:ℤ)-1 by omega)
    (sub_pos.mpr hg)
  unfold frame at he he'
  linarith only [hp,he,he',hc]

theorem cell_balanced {n a b : ℕ} (h : Cell n a b) (opt : Optimal n 2 [a]) :
    a ≤ b+2 := by
  by_contra! hgt
  have he := frame_eq h
  have hedge := cell_edge h opt
  obtain ⟨ha,hn,hb,hl,hu⟩ := h
  have h' : Cell n (a-1) (b+1) := by
    refine ⟨by omega,by omega,by omega,by simpa using hedge,?_⟩
    rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_one]
    omega
  have hv : Valid [a-1] n := by simp only [Valid]; omega
  have hc : (total [a] n : ℤ) ≤ total [a-1] n := by
    exact_mod_cast opt.2.2 [a-1] hv rfl
  have he' := frame_eq h'
  rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,Nat.cast_add,Nat.cast_one] at he'
  have hg : (b:ℤ)*(a-1:ℤ) ≤ n := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ a)]
    exact_mod_cast hedge
  have hp := mul_nonneg (show (0:ℤ) ≤ (a:ℤ)-b-1 by omega) (sub_nonneg.mpr hg)
  unfold frame at he he'
  have hcost : total [a-1] n ≤ total [a] n := by
    have : (total [a-1] n:ℤ) ≤ total [a] n := by linarith only [hp,he,he']
    omega
  have ho : Optimal n 2 [a-1] := ⟨hv,rfl,fun ds v l => hcost.trans (opt.2.2 ds v l)⟩
  have he'' := cell_edge h' ho
  have hl' : n < b*(a-1)+1 := by
    by_contra! hh
    have hh' : (b:ℤ)*(a-1:ℤ) < n := by
      rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ a)]
      exact_mod_cast (show b*(a-1) < n by omega)
    have hh'' := mul_pos (show (0:ℤ) < (a:ℤ)-b-1 by omega) (sub_pos.mpr hh')
    linarith only [he,he',hc,hh'']
  rw [Nat.add_mul,one_mul,Nat.mul_sub,Nat.mul_one] at he''
  have := Nat.mul_le_mul_left b (by omega : 2 ≤ a-1)
  omega

theorem dual {n a b : ℕ} (h : Cell n a b) (opt : Optimal n 2 [a]) :
    Cell n b a ∧ Optimal n 2 [b] := by
  have hedge := cell_edge h opt
  have he := frame_eq h
  obtain ⟨ha,hn,hb,hl,hu⟩ := h
  have hbn : b ≤ n := by
    have := Nat.mul_le_mul_right a (show 1 ≤ b-1 by omega)
    have h' := Nat.mul_le_mul_left (b-1) ha
    omega
  have hh : Cell n b a := ⟨hb,hbn,ha,by rw [Nat.mul_comm]; exact hedge,
    by rw [Nat.mul_comm]; exact hu⟩
  have he' := frame_eq hh
  have hc : total [b] n ≤ total [a] n := by
    unfold frame at he he'
    have : (total [b] n:ℤ) ≤ total [a] n := by linarith only [he,he']
    omega
  have hv : Valid [b] n := by simp only [Valid]; omega
  exact ⟨hh,hv,rfl,fun ds v l => hc.trans (opt.2.2 ds v l)⟩

theorem upper_two {n a b : ℕ} {t : ℝ} (h : Cell n a b) (opt : Optimal n 2 [a])
    (ht : 0 ≤ t) (root : t^2 = n) : (a:ℝ) ≤ t+2 := by
  have h₁ := cell_balanced h opt
  have h₂ := cell_edge h opt
  have h₃ : (a-2)*(a-2) ≤ n := (Nat.mul_le_mul (by omega : a-2 ≤ b)
    (by omega : a-2 ≤ a-1)).trans h₂
  have ha := h.1
  have h₄ : ((a:ℝ)-2)*((a:ℝ)-2) ≤ n := by
    have he : (↑(a-2):ℝ) = (a:ℝ)-2 := by rw [Nat.cast_sub ha]; norm_num
    rw [← he]
    exact_mod_cast h₃
  nlinarith [show (2:ℝ) ≤ a by exact_mod_cast ha]

theorem five_candidates {n a : ℕ} {t : ℝ} (opt : Optimal n 2 [a])
    (ht : 0 ≤ t) (root : t^2 = n) : |(a:ℝ)-t| ≤ 2 := by
  obtain ⟨ha,hn,_⟩ := (show 2 ≤ a ∧ a ≤ n ∧ Valid [] (a-1) from opt.1)
  have h := cell_of ha hn
  obtain ⟨hd,ho⟩ := dual h opt
  have hu := upper_two h opt ht root
  have hb := upper_two hd ho ht root
  have h₁ : (n:ℝ) < (↑(n/a+1):ℝ)*a := by exact_mod_cast h.2.2.2.2
  have h₂ := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ a by positivity)
  rw [abs_le]
  constructor
  · by_contra! he
    have hp := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ t-2 by linarith)
      (by linarith : 0 ≤ t+2)
    linarith
  · linarith

end Coins
