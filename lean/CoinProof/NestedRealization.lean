import CoinProof.ReducedList

noncomputable section
namespace Coins

/-- Pick a single integer coin with a prescribed top quotient and a nearby
nested phase. The nested error is measured modulo an integer, so the
construction also works at phase boundaries. -/
theorem nested_round_step {a b q : ℕ} {θ φ : ℝ} (ha : 0 < (a:ℝ))
    (hb : 0 < (b:ℝ)) (hq : 2 ≤ q)
    (lo : ((a:ℝ)+1)/2 < (b:ℝ)*θ)
    (hi : (b:ℝ)*θ+((a:ℝ)+1)/2 < b) :
    ∃ c : ℕ, b < c ∧ c/b=q ∧
      |frac b c-θ| ≤ ((a:ℝ)+1)/(2*b) ∧
      ∃ z : ℤ, |frac b c*((b:ℝ)/a)-φ-z| ≤ 1/(2*a) := by
  let z : ℤ := round (((b:ℝ)*θ)/a-φ)
  let R : ℤ := round ((a:ℝ)*((z:ℝ)+φ))
  have hz : |(b:ℝ)*θ/a-φ-z| ≤ 1/2 := abs_sub_round _
  have hR : |(a:ℝ)*((z:ℝ)+φ)-R| ≤ 1/2 := abs_sub_round _
  have he : |(a:ℝ)*((z:ℝ)+φ)-(b:ℝ)*θ| ≤ a/2 := by
    rw [show (a:ℝ)*((z:ℝ)+φ)-(b:ℝ)*θ =
        -((b:ℝ)*θ/a-φ-z)*a by field_simp <;> ring,
      abs_mul,abs_neg,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right hz ha.le).trans_eq (by ring)
  have hclose : |(R:ℝ)-(b:ℝ)*θ| ≤ ((a:ℝ)+1)/2 := by
    have hh := abs_sub_le (R:ℝ) ((a:ℝ)*((z:ℝ)+φ)) ((b:ℝ)*θ)
    rw [abs_sub_comm (R:ℝ) ((a:ℝ)*((z:ℝ)+φ))] at hh
    linarith only [hh,hR,he]
  obtain ⟨hl,hu⟩ := abs_le.mp hclose
  have hpos : (0:ℝ) ≤ R := by linarith
  have hlt : (R:ℝ) < b := by linarith
  let r : ℕ := R.toNat
  have hcast : (r:ℝ) = R := by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hpos : 0 ≤ R)
  have hr : r < b := by rw [← hcast] at hlt; exact_mod_cast hlt
  let c := r+b*q
  have hbn : 0 < b := by exact_mod_cast hb
  have hcb : b < c := by
    have hh := Nat.mul_le_mul_left b hq
    unfold c
    omega
  have hrem : c%b = r := by
    rw [show c=r+b*q from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have hquot : c/b=q := by
    rw [show c=r+b*q from rfl,Nat.add_mul_div_left _ _ hbn,Nat.div_eq_of_lt hr,Nat.zero_add]
  have hf : frac b c=(R:ℝ)/b := by rw [frac,hrem,hcast]
  refine ⟨c,hcb,hquot,?_,z,?_⟩
  · rw [hf,show (R:ℝ)/b-θ=((R:ℝ)-b*θ)/b by field_simp <;> ring,abs_div,abs_of_pos hb]
    apply (div_le_div_of_nonneg_right hclose hb.le).trans_eq
    ring
  · rw [hf,show (R:ℝ)/b*((b:ℝ)/a)-φ-z =
        ((R:ℝ)-a*((z:ℝ)+φ))/a by field_simp <;> ring,abs_div,abs_of_pos ha,
      abs_sub_comm (R:ℝ)]
    apply (div_le_div_of_nonneg_right hR ha.le).trans_eq
    ring

def previousRatio : List ℕ → ℕ → ℝ
  | [], a => a
  | d::_, a => (a:ℝ)/d

def nestedMass : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => match cs with
      | [] => 0
      | d::ds => frac a n*((a:ℝ)/d)+nestedMass (d::ds) a

def bottomRemainder : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::cs, n => match cs with
      | [] => n%a
      | d::ds => bottomRemainder (d::ds) a

def lagDrift (t : ℝ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | a::cs, n => frac a n*(previousRatio cs a-t)+lagDrift t cs a

theorem nested_sum_identity {cs : List ℕ} {n : ℕ} (v : Valid cs n) (t : ℝ) :
    nestedMass cs n+(bottomRemainder cs n:ℝ)=t*mass cs n+lagDrift t cs n := by
  induction cs generalizing n with
  | nil => simp [nestedMass,bottomRemainder,mass,lagDrift]
  | cons a cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le a 1)
    have ha := vp hv
    cases cs with
    | nil =>
      rw [nestedMass,bottomRemainder,mass_cons,lagDrift,previousRatio]
      simp [mass,lagDrift,frac]
      field_simp <;> ring
    | cons d ds =>
      rw [nestedMass,bottomRemainder,mass_cons,lagDrift,previousRatio]
      linarith only [ih hv]

/-- Earlier phase deviations are multiplied only by bounded ratio offsets
once the large common scale has been extracted. -/
theorem lag_drift_bound {cs : List ℕ} {n : ℕ} {t θ D δ : ℝ}
    (b : All (fun x => |x-t| ≤ D) cs n) (hd : 0 ≤ D)
    (p : ∀ i, |phases cs n i-θ| ≤ δ) :
    |lagDrift t cs n-θ*(ratioSum cs n-previousRatio cs n-(cs.length:ℝ)*t)| ≤
      (cs.length:ℝ)*δ*D := by
  induction cs generalizing n with
  | nil => simp [lagDrift,ratioSum,previousRatio]
  | cons a cs ih =>
    have hp : |frac a n-θ| ≤ δ := by simpa [phases] using p (0 : Fin (cs.length+1))
    have ht : ∀ i, |phases cs a i-θ| ≤ δ := fun i => by simpa [phases] using p i.succ
    have hh := ih b.2 ht
    have hb : |previousRatio cs a-t| ≤ D := by
      cases cs with
      | nil => exact b.2
      | cons d ds => exact b.2.1
    have eq : lagDrift t (a::cs) n-θ*(ratioSum (a::cs) n-previousRatio (a::cs) n-((a::cs).length:ℝ)*t) =
      (frac a n-θ)*(previousRatio cs a-t)+
        (lagDrift t cs a-θ*(ratioSum cs a-previousRatio cs a-(cs.length:ℝ)*t)) := by
      simp only [lagDrift,ratioSum,previousRatio,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hh,mul_le_mul hp hb (abs_nonneg _) (by linarith [abs_nonneg (frac a n-θ)])]


def quotientRow : List ℕ → ℕ → List ℕ
  | [], a => [a]
  | a::cs, n => n/a :: quotientRow cs a

theorem quotient_row_length (cs : List ℕ) (n : ℕ) :
    (quotientRow cs n).length=cs.length+1 := by
  induction cs generalizing n with
  | nil => rfl
  | cons a cs ih => simp [quotientRow,ih]

theorem quotient_row_sum (cs : List ℕ) (n : ℕ) :
    (quotientRow cs n).sum=firstRow cs n := by
  induction cs generalizing n with
  | nil => simp [quotientRow,firstRow]
  | cons a cs ih => simp [quotientRow,firstRow,ih]

def nestedNear (t φ : ℝ) : List ℕ → ℕ → Prop
  | [], _ => True
  | [_], _ => True
  | a::d::cs, n =>
    (∃ z : ℤ, |frac a n*((a:ℝ)/d)-φ-z| ≤ 1/t) ∧ nestedNear t φ (d::cs) a

theorem top_ratio (cs : List ℕ) (a : ℕ) {P : ℝ → Prop} (b : All P cs a) :
    P ((a:ℝ)/(cs.headD 1)) := by
  cases cs with
  | nil => simpa using b
  | cons d cs => exact b.1

theorem top_coin_lower {cs : List ℕ} {a : ℕ} {t D : ℝ}
    (v : Valid cs a) (b : All (Band t D) cs a) : t/2 ≤ a := by
  induction cs generalizing a with
  | nil => exact b.1
  | cons d cs ih =>
    have hv := valid_up v.2.2 (Nat.sub_le d 1)
    exact (ih hv b.2).trans (by exact_mod_cast v.2.1)

theorem prescribed_prefix {qs : List ℕ} {t D θ φ : ℝ}
    (ht : 32 ≤ t) (hd : 0 ≤ D) (wide : 2*(D+1) ≤ t)
    (hθ : 1/8 ≤ θ) (hθ' : θ ≤ 7/8)
    (nonempty : qs ≠ []) (hq : ∀ q ∈ qs, |(q:ℝ)+θ-t| ≤ D) :
    ∃ cs a, quotientRow cs a=qs ∧ Valid cs (a-1) ∧
      All (Band t (D+1)) cs a ∧ Near θ t cs a ∧ nestedNear t φ cs a := by
  induction qs with
  | nil => contradiction
  | cons q qs ih =>
    have hp : |(q:ℝ)+θ-t| ≤ D := hq q (by simp)
    have hq₂ : 2 ≤ q := by
      have hh := (abs_le.mp hp).1
      have h : (2:ℝ) ≤ q := by linarith
      exact_mod_cast h
    cases qs with
    | nil =>
      have hdev : |(q:ℝ)-t| ≤ D+1 := by
        have h := abs_sub_le ((q:ℝ)+θ) t θ
        obtain ⟨hl,hu⟩ := abs_le.mp hp
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      exact ⟨[],q,rfl,by rw [Valid]; omega,
        ⟨by linarith [(abs_le.mp hdev).1],by linarith [(abs_le.mp hdev).2],hdev⟩,trivial,trivial⟩
    | cons q' qs =>
      obtain ⟨cs,a,hr,v,b,near,deep⟩ :=
        ih (by simp) (fun u hu => hq u (List.mem_cons_of_mem q hu))
      let d := cs.headD 1
      have hv := valid_up v (Nat.sub_le a 1)
      have ha := vp hv
      have ha' : 2 ≤ a := by
        have hh := vp v
        have hh' : 0 < a-1 := by exact_mod_cast hh
        omega
      have hd' : (1:ℝ) ≤ d := by
        cases cs with
        | nil => norm_num [d]
        | cons e cs =>
          change (1:ℝ) ≤ e
          exact_mod_cast (show 1 ≤ e by have := hv.1; omega)
      have hdp : 0 < (d:ℝ) := by linarith
      have hh := top_ratio cs a b
      have hb : (t/2)*d ≤ a := (le_div_iff₀ hdp).mp hh.1
      have hbig : 16*(d:ℝ) ≤ a := by
        linarith only [hb,mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ t/2 by linarith) hdp.le]
      have hlow : ((d:ℝ)+1)/2 < a*θ := by
        nlinarith only [mul_le_mul_of_nonneg_left hθ ha.le,hbig,hd']
      have hhigh : (a:ℝ)*θ+((d:ℝ)+1)/2 < a := by
        nlinarith only [mul_le_mul_of_nonneg_left hθ' ha.le,hbig,hd']
      obtain ⟨c,hac,hquot,hphase,z,hz⟩ := nested_round_step hdp ha hq₂ hlow hhigh
      have he : |frac a c-θ| * t ≤ 2 := by
        have h := mul_le_mul_of_nonneg_right hphase (show 0 ≤ t by linarith)
        rw [div_mul_eq_mul_div] at h
        apply h.trans
        rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)*a)]
        nlinarith only [hb,mul_le_mul_of_nonneg_right hd' (show 0 ≤ t by linarith)]
      have hphase' : |frac a c-θ| ≤ 1 := by
        by_contra! h
        have hh := mul_lt_mul_of_pos_right h (show 0 < t by linarith)
        nlinarith only [he,ht,hh]
      have hx : (c:ℝ)/a = q+frac a c := by rw [frac_eq ha,hquot]
      have hdev : |(c:ℝ)/a-t| ≤ D+1 := by
        rw [hx,show (q:ℝ)+frac a c-t = ((q:ℝ)+θ-t)+(frac a c-θ) by ring]
        exact (abs_add_le _ _).trans (add_le_add hp hphase')
      refine ⟨a::cs,c,?_,⟨ha',by omega,v⟩,⟨⟨by linarith [(abs_le.mp hdev).1],by linarith [(abs_le.mp hdev).2],hdev⟩,b⟩,⟨he,near⟩,?_⟩
      · simp [quotientRow,hquot,hr]
      · cases cs with
        | nil => trivial
        | cons e cs =>
          have he' : t/2 ≤ e := top_coin_lower (valid_up v.2.2 (Nat.sub_le e 1)) b.2
          have hd'' : t/2 ≤ d := he'
          refine ⟨⟨z,?_⟩,deep⟩
          apply hz.trans
          apply (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)*d) (by linarith : 0 < t)).mpr
          linarith

end Coins
