import Window.Middle.Start

namespace Window.Middle
open Finset
noncomputable section


open scoped Classical
variable {lo k A Z r a b d : ℕ}

def wt (lo k a : ℕ) := harmonic lo k a / a
theorem wt_nn (lo k a : ℕ) : 0 ≤ wt lo k a :=
  div_nonneg (harmonic_nn _ _ _) (by positivity)

private theorem support_mul {i : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : i ∈ support lo k (a*b).divisors) :
    ∃ d ∈ b.divisors, i*d ∈ support lo k a.divisors := by
  obtain ⟨s,hs,hh⟩ := in_support.mp hi
  obtain ⟨c,d,hc,hd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hs).1
  refine ⟨d,Nat.mem_divisors.mpr ⟨hd,hb.ne'⟩,in_support.mpr
    ⟨c,Nat.mem_divisors.mpr ⟨hc,ha.ne'⟩,?_⟩⟩
  rwa [show c*(i*d) = c*d*i by ring]

private theorem support_dilate (g : RangeOK lo k A Z r)
    (ha : 0 < a) (hd : 0 < d) (hau : a*d ≤ A) (S : Finset ℕ) :
    (∑ i ∈ S, if i*d ∈ support lo k a.divisors then (1:ℝ)/i else 0) ≤
      2*harmonic lo k a := by
  have hz := g.zp
  have ha' := g.ap
  have hr := g.rp
  have hle : a.divisors.card * Z ≤ r := by
    have h1 := (Nat.le_self_pow (by decide : 200 ≠ 0) Z).trans g.az
    have h2 := (Nat.card_divisors_le_self a).trans ((Nat.le_mul_of_pos_right a hd).trans hau)
    exact (Nat.mul_le_mul h2 h1).trans (by
      rw [← sq]; exact (Nat.pow_le_pow_right ha' (show 2 ≤ 6 by decide)).trans g.scale)
  have hl : r*d*a ≤ lo := by
    rw [mul_assoc,mul_comm d]
    exact (Nat.mul_le_mul_left r (hau.trans (Nat.le_self_pow (by decide : 4 ≠ 0) A))).trans g.low
  have he : (a.divisors.card:ℝ)*(1/r) ≤ harmonic lo k a := by
    apply le_trans _ (harmonic_lower g ha)
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hle
  have h1 := (abs_le.mp (harmonic_shift (k:=k) hd hr hl)).2
  rw [← sum_filter] at h1 ⊢
  apply le_trans _ (show (∑ i ∈ support lo k a.divisors with d ∣ i, (d:ℝ)/i)
      ≤ 2*harmonic lo k a by linarith only [he,h1])
  apply sum_le_sum_of_injOn (· * d)
  · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_right hd eq
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp hi).2,dvd_mul_left _ _⟩
  · intro i _
    rw [Nat.cast_mul]
    by_cases hi : i = 0
    · simp [hi]
    have := Nat.pos_of_ne_zero hi
    exact le_of_eq (by field_simp)
  · intros; positivity

theorem wt_mul (g : RangeOK lo k A Z r) (ha : 0 < a) (hb : 0 < b)
    (h : a*b ≤ A) :
    wt lo k (a*b) ≤ 2*b.divisors.card*wt lo k a/b := by
  let S := support lo k (a*b).divisors
  let f (i d : ℕ) : ℝ := if i*d ∈ support lo k a.divisors then 1/i else 0
  have he : harmonic lo k (a*b) ≤ b.divisors.card*(2*harmonic lo k a) := by
    calc
      _ ≤ ∑ i ∈ S, ∑ d ∈ b.divisors, f i d := by
        apply sum_le_sum
        intro i hi
        obtain ⟨d,hd,hh⟩ := support_mul ha hb hi
        have hn : ∀ j ∈ b.divisors, 0 ≤ f i j := by
          intros; unfold f; split <;> positivity
        exact (show (1:ℝ)/i ≤ f i d by simp [f,hh]).trans (single_le_sum hn hd)
      _ ≤ ∑ _d ∈ b.divisors, 2*harmonic lo k a := by
        rw [sum_comm]
        apply sum_le_sum
        intro d hd
        exact support_dilate g ha (Nat.pos_of_mem_divisors hd)
          ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hb (Nat.mem_divisors.mp hd).1)).trans h) S
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  unfold wt
  rw [Nat.cast_mul]
  apply le_trans (div_le_div_of_nonneg_right he (by positivity))
  exact le_of_eq (by ring)

end
end Window.Middle
