import Window.Middle.Support

namespace Window.Middle
open Finset
noncomputable section

def harmonic (lo k a : ℕ) := ∑ i ∈ support lo k a.divisors, (1:ℝ)/i

private def jump (d i : ℕ) : ℝ := (if d ∣ i then (d:ℝ)/i else 0) - 1/i

private theorem jump_eq (d i : ℕ) :
    jump d (i+1) = (((i%d:ℕ):ℝ) - (((i+1)%d:ℕ):ℝ)) / (i+1:ℝ) := by
  have h1 := Nat.mod_add_div (i+1) d
  have h2 := Nat.mod_add_div i d
  rw [Nat.succ_div] at h1
  unfold jump
  push_cast
  by_cases h : d ∣ (i+1)
  · rw [ite_eq_left h] at h1 ⊢
    have he : ((i%d:ℕ):ℝ) + 1 = (((i+1)%d:ℕ):ℝ) + d := by
      exact_mod_cast (show i%d+1 = (i+1)%d+d by linarith)
    rw [← sub_div]
    congr 1
    linarith
  · rw [ite_eq_right h] at h1 ⊢
    have he : ((i%d:ℕ):ℝ) + 1 = (((i+1)%d:ℕ):ℝ) := by
      exact_mod_cast (show i%d+1 = (i+1)%d by linarith)
    rw [← he]
    ring

private theorem jump_bound {x d : ℕ} (hd : 0 < d) (hx : 0 < x) (y : ℕ) :
    |∑ i ∈ Ioc x y, jump d i| ≤ (d:ℝ)/x := by
  rcases le_or_gt x y with h|h
  · have aux : (∑ i ∈ Ioc x y, jump d i) + ((y%d:ℕ):ℝ)/y ≤ (d:ℝ)/x ∧
        -(∑ i ∈ Ioc x y, jump d i) + ((d:ℝ)-((y%d:ℕ):ℝ))/y ≤ (d:ℝ)/x := by
      induction y, h using Nat.le_induction with
      | base =>
        simp only [Ioc_self,sum_empty,zero_add,neg_zero]
        constructor
        · gcongr; exact (Nat.mod_lt x hd).le
        · gcongr; simp
      | succ y hy ih =>
        have hy0 := hx.trans_le hy
        have hp : ((y%d:ℕ):ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt y hd).le
        have e1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (y%d))
          (by positivity : (0:ℝ)<y) (show (y:ℝ) ≤ y+1 by linarith)
        have e2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hp)
          (by positivity : (0:ℝ)<y) (show (y:ℝ) ≤ y+1 by linarith)
        rw [sum_Ioc_succ_top hy, jump_eq]
        push_cast
        simp only [sub_div] at e2 ih ⊢
        constructor <;> linarith only [ih.1,ih.2,e1,e2]
    have hp : ((y%d:ℕ):ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt y hd).le
    have e1 : 0 ≤ ((d:ℝ)-((y%d:ℕ):ℝ))/y := div_nonneg (sub_nonneg.mpr hp) (by positivity)
    have e2 : 0 ≤ ((y%d:ℕ):ℝ)/y := by positivity
    exact abs_le.mpr (by constructor <;> linarith)
  · rw [Ioc_eq_empty_of_le h.le,sum_empty,abs_zero]; positivity

theorem harmonic_shift {lo k a d r : ℕ} (hd : 0 < d) (hr : 0 < r) (hl : r*d*a ≤ lo) :
    |(∑ i ∈ support lo k a.divisors, if d ∣ i then (d:ℝ)/i else 0) - harmonic lo k a| ≤
      (a.divisors.card:ℝ) * (1/r) := by
  unfold harmonic
  rw [← sum_sub_distrib]
  apply sum_support (f:=jump d)
  intro s hs u hu
  have hs0 := Nat.pos_of_mem_divisors hs
  have hus : r*d ≤ u := le_trans ((Nat.le_div_iff_mul_le hs0).mpr
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hs).2)
      (Nat.mem_divisors.mp hs).1)).trans hl)) hu
  have hu0 := (Nat.mul_pos hr hd).trans_le hus
  apply (jump_bound hd hu0 _).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hus

end
end Window.Middle
