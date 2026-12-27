import CoinProof.Cells
import CoinProof.Near

noncomputable section
namespace Coins

theorem two_total (a L : ℕ) (ha : 0 < (a:ℝ)) :
    (total [a] L:ℝ) = (L:ℝ)^2/(2*a)-L/2+(L:ℝ)*((a:ℝ)-1)/2 -
      (a:ℝ)*(a-1:ℝ)/2*P (frac a L) := by
  have he := congrArg (fun z : ℤ => (z:ℝ)) (two_prefix a L (by exact_mod_cast ha))
  dsimp only at he
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at he
  unfold P frac
  field_simp
  linarith only [he]

theorem two_exact {a n : ℕ} (ha : 0 < (a:ℝ)) (hn : 0 < (n:ℝ)) :
    mean [a] n = ((a:ℝ)+(n:ℝ)/a-2)/2 -
      (a:ℝ)*(a-1:ℝ)/(2*n)*P (frac a n) := by
  rw [mean,two_total _ _ ha]
  field_simp
  ring

def G (a n : ℕ) (t : ℝ) :=
  let p := P (frac a n)
  (((a:ℝ)+(n:ℝ)/a)-p)/2-1+(1-2*((a:ℝ)-t))/(2*t)*p

theorem two_refined {a n : ℕ} {t : ℝ} (ha : 0 < (a:ℝ)) (ht : 0 < t)
    (root : t^2 = n) :
    mean [a] n = G a n t - (((a:ℝ)-t)^2-(a-t))*P (frac a n)/(2*t^2) := by
  have hn : 0 < (n:ℝ) := by rw [← root]; positivity
  rw [two_exact ha hn]
  unfold G
  dsimp only
  rw [← root]
  field_simp
  ring

theorem two_uniform {a n : ℕ} {t : ℝ} (ha : 0 < (a:ℝ)) (ht : 0 < t)
    (root : t^2 = n) (hd : |(a:ℝ)-t| ≤ 2) :
    |mean [a] n-G a n t| ≤ 3/(4*n) := by
  obtain ⟨hl,hu⟩ := frac_mem ha n
  have hp : 0 ≤ P (frac a n) := mul_nonneg hl (by linarith)
  have he : P (frac a n) ≤ 1/4 := by unfold P; nlinarith [sq_nonneg (frac a n-1/2)]
  rw [two_refined ha ht root,sub_right_comm,sub_self,zero_sub,abs_neg,← root]
  exact two_remainder t _ _ ht hd hp he

def triple (a u v p q r : ℝ) :=
  (a+u+v-3)/2-(a-1)/(2*u)*p-(u-1)/(2*v)*q-a*(a-1)/(2*(a*u*v))*r

theorem three_exact {a b n : ℕ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ))
    (hn : 0 < (n:ℝ)) :
    mean [b,a] n = triple a ((b:ℝ)/a) ((n:ℝ)/b) (P (frac a b))
      (P (frac b n)) (P (frac a (n%b)) - frac b n * P (frac a b)) := by
  let R := fun L => -((a:ℝ)*(a-1:ℝ)/2*P (frac a L))
  have e : ∀ L : ℕ, (total [a] L:ℝ) =
      (L:ℝ)^2/(2*a)-L/2+L*((a-1:ℝ)/2)+R L := by
    intro L
    rw [two_total a L ha]
    unfold R
    ring
  have h := layer_eq (cs:=[a]) hb hn ha e
  have he : correction [a] b n =
      -((b:ℝ)/a-1)/(2*((n:ℝ)/b))*P (frac b n) +
      (R (n%b) - frac b n * R b)/n := by
    have d := div_pos hn hb
    apply mul_right_cancel₀ d.ne'
    calc
      _ = ((n:ℝ)/b-b/a+1)*P (frac b n)/2 + (R (n%b)-frac b n * R b)/b -
          P (frac b n)/2*((n:ℝ)/b) := by linarith only [h]
      _ = _ := by field_simp; ring
  rw [signed_step [a] b n (by exact_mod_cast hb) (by exact_mod_cast hn), he,two_exact ha hb]
  unfold triple R
  field_simp
  ring

end Coins
