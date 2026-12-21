import Window.Middle.Recursion

namespace Window.Middle
open Finset
noncomputable section


structure RangeOK (lo k A Z r : ℕ) : Prop where
  z : 2 ≤ Z
  az : Z^200 ≤ A
  scale : A^6 ≤ r
  room : 8*r^23 ≤ k
  low : r*A^4 ≤ lo
  width : k ≤ Z*(k-lo)

variable {lo k A Z r x h a : ℕ}

theorem RangeOK.zp (g : RangeOK lo k A Z r) : 0 < Z := Nat.lt_of_succ_lt g.z
theorem RangeOK.ap (g : RangeOK lo k A Z r) : 0 < A :=
  (Nat.pow_pos g.zp).trans_le g.az
theorem RangeOK.rp (g : RangeOK lo k A Z r) : 0 < r :=
  (Nat.pow_pos g.ap).trans_le g.scale
theorem RangeOK.kp (g : RangeOK lo k A Z r) : 0 < k :=
  (Nat.mul_pos (by decide) (Nat.pow_pos g.rp)).trans_le g.room

theorem harmonic_nn (lo k a : ℕ) : 0 ≤ harmonic lo k a :=
  sum_nonneg fun _ _ => by positivity

theorem harmonic_lower (g : RangeOK lo k A Z r) (ha : 0 < a) :
    1/(Z:ℝ) ≤ harmonic lo k a := by
  have hk := g.kp
  have hz := g.zp
  have sub : Ioc lo k ⊆ support lo k a.divisors := by
    intro i hi
    apply in_support.mpr
    exact ⟨1,Nat.one_mem_divisors.mpr ha.ne', by simpa using mem_Ioc.mp hi⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  calc
    _ ≤ ∑ _i ∈ Ioc lo k, (1:ℝ)/k := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      have he : (k:ℝ) ≤ Z*↑(k-lo) := by exact_mod_cast g.width
      field_simp
      linarith
    _ ≤ _ := sum_le_sum fun i hi => one_div_le_one_div_of_le
      (by exact_mod_cast (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1)) (by exact_mod_cast (mem_Ioc.mp hi).2)

private theorem margin (g : RangeOK lo k A Z r) {d e : ℕ} (ha : a ≤ A) (hs : d*e ≤ A^3) :
    28 * (a.divisors.card:ℝ) * (d*e) * a * Z * (30*Z:ℝ)^8 ≤ r := by
  have hc : 28*30^8*Z^9 ≤ A := by
    calc
      _ ≤ Z^50 * Z^9 := by
        apply Nat.mul_le_mul_right
        exact le_trans (by norm_num : 28*30^8 ≤ 2^50) (Nat.pow_le_pow_left g.z _)
      _ ≤ Z^200 := by rw [← pow_add]; exact Nat.pow_le_pow_right g.zp (by decide)
      _ ≤ _ := g.az
  have hm : 28 * a.divisors.card * (d*e) * a * Z * (30*Z)^8 ≤ r := by
    calc
      _ = 28*30^8*Z^9*a.divisors.card*(d*e)*a := by ring
      _ ≤ A*A*A^3*A := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc
        ((Nat.card_divisors_le_self a).trans ha)) hs) ha
      _ = A^6 := by ring
      _ ≤ _ := g.scale
  exact_mod_cast hm

private theorem lg_pow_mono {z i j : ℕ} (hz : 0 < z) (h : z^i ≤ j) :
    (i:ℝ)*lg z ≤ lg j := by rw [← lg_pow]; exact lg_mono (Nat.pow_pos hz) h

theorem start (g : RangeOK lo k A Z r) (hj : WindowRange k r x h)
    (ha : 0 < a) (hau : a ≤ A) :
    initial ⟨lo,k,a,x,h⟩ (main lo k a h) (600*lg Z) := by
  intro d e hd he hl
  have hz := g.zp
  have hr := g.rp
  have hde : d*e ≤ Z^600 := by
    by_contra! hh
    have hq := lg_pow_mono hz hh.le
    norm_num at hq
    linarith
  have hs : d*e ≤ A^3 := hde.trans (by
    rw [show 600=200*3 by decide,pow_mul]; exact Nat.pow_le_pow_left g.az _)
  have hs' : a*d*e ≤ r := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul hau hs).trans ((show A*A^3 ≤ A^6 by
      rw [← pow_succ']; exact Nat.pow_le_pow_right g.ap (by decide)).trans g.scale)
  have hlo : r*d*a ≤ lo := by
    rw [mul_assoc]
    apply le_trans _ g.low
    apply Nat.mul_le_mul_left
    rw [show A^4 = A^3*A by ring]
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right d he).trans hs) hau
  let R := 600*lg Z-lg (d*e)
  have hR : 0 < R := sub_pos.mpr hl
  have hur : R ≤ 600*(Z:ℝ) := by
    dsimp [R]
    linarith [lg_le hz, lg_nn (d*e)]
  have hfrac : 1/(30*(Z:ℝ)) ≤ 20/R := by field_simp; linarith
  have hM : 0 ≤ main lo k a h := mul_nonneg (by positivity) (harmonic_nn _ _ _)
  have hden : 0 < (d:ℝ)*e := by positivity
  rw [scaled,Nat.primesLE_zero,box_empty _ he]
  change |(d:ℝ)*e*lattice lo k a d e x h-main lo k a h| ≤ err _ _ _
  have hlat := lattice_estimate ha hd he hr g.room hs' hlo hj
  calc
    _ = ((d:ℝ)*e) * |lattice lo k a d e x h - main lo k a h/(d*e)| := by
      rw [← abs_of_pos hden,← abs_mul,abs_of_pos hden,mul_sub,mul_div_cancel₀ _ hden.ne']
    _ ≤ ((d:ℝ)*e)*remainder a h r := mul_le_mul_of_nonneg_left hlat hden.le
    _ ≤ ((h:ℝ)/a * (1/Z))*(1/(30*Z))^8 := by
      have hm := mul_le_mul_of_nonneg_left (margin g hau hs) (Nat.cast_nonneg (α:=ℝ) h)
      unfold remainder
      field_simp
      linarith only [hm]
    _ ≤ main lo k a h * (20/R)^8 := mul_le_mul
      (mul_le_mul_of_nonneg_left (harmonic_lower g ha) (by positivity))
        (pow_le_pow_left₀ (by positivity) hfrac _) (by positivity) hM
    _ = _ := by simp [err,R]

end
end Window.Middle
