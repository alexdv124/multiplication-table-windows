import Window.Middle.Euler

namespace Window.Middle
open Finset
noncomputable section

/-- Error invariant for a decreasing-prime inclusion-exclusion recursion.
    R is the logarithm of the remaining level. -/
def err (M u R : ℝ) := M * (20/R)^8 * u^6

theorem err_nn {M : ℝ} (hm : 0 ≤ M) (u R : ℝ) : 0 ≤ err M u R := by
  unfold err; positivity

theorem err_next {M u R p : ℝ} (hm : 0 ≤ M) (hp : 2 ≤ p) :
    err M u R * (1+6/p) ≤ err M (p/(p-1)*u) R := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hle : 1+6/p ≤ (p/(p-1))^6 := by
    have hb := one_add_mul_le_pow (by linarith [show 0 < 1/p by positivity] : -2 ≤ 1/p) 6
    norm_num at hb
    calc
      _ = 1+6*(1/p) := by ring
      _ ≤ (1+1/p)^6 := by simpa only [one_div] using hb
      _ ≤ _ := by gcongr; field_simp; linarith
  refine (mul_le_mul_of_nonneg_left hle (err_nn hm u R)).trans ?_
  unfold err; rw [mul_pow]; exact le_of_eq (by ring)

theorem err_child {R S M u : ℝ} (hm : 0 ≤ M) (hr : 0 < R) (hs : 9*R ≤ 10*S) :
    err M u S ≤ 12/5 * err M u R := by
  have hs0 : 0 < S := by linarith
  have he : 20/S ≤ 10/9*(20/R) := by field_simp; linarith
  calc
    _ ≤ M * (10/9*(20/R))^8 * u^6 := by unfold err; gcongr
    _ = (10/9)^8 * err M u R := by unfold err; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (err_nn hm u R)

theorem err_stop {M u R : ℝ} (hm : 0 ≤ M) (hu : 0 < u) (hr : 0 < R)
    (hs : R ≤ 20*u) : M/u^2 ≤ err M u R := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ 20/R*u := by field_simp; linarith
  have h2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=8)) hm
  unfold err
  rw [mul_pow] at h2
  linarith only [h2]

private theorem change_density {M u p : ℝ} (hu : 0 < u) (hp : 2 ≤ p) :
    M/(p/(p-1)*u)^2 = M/u^2 - M/u^2/p - M/u^2/p + M/u^2/p^2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  field_simp; ring

theorem stopped {M p u R a a' : ℝ} (hm : 0 ≤ M) (hp : 2 ≤ p) (hu : 0 < u)
    (hr : 0 < R) (hs : R ≤ 20*u) (h : |a-M/u^2| ≤ err M u R)
    (ha : 0 ≤ a') (hle : a' ≤ a) :
    |a'-M/(p/(p-1)*u)^2| ≤ err M (p/(p-1)*u) R := by
  have hp0 : 0 < p := by linarith
  have he := err_stop hm hu hr hs
  have hn := err_next (R:=R) (u:=u) hm hp
  have hv : M/(p/(p-1)*u)^2 ≤ M/u^2 := by
    have hp1 : 0 < p-1 := by linarith
    have hu' : u ≤ p/(p-1)*u := by field_simp; nlinarith
    gcongr
  have hv' : M/u^2 - M/(p/(p-1)*u)^2 ≤ 2*err M u R/p := by
    rw [change_density hu hp]
    have hh := div_le_div_of_nonneg_right he hp0.le
    have h0 : 0 ≤ M/u^2/p^2 := by positivity
    simp only [div_eq_mul_inv] at hh h0 ⊢
    linarith only [hh,h0]
  have h0 := div_nonneg (err_nn hm u R) hp0.le
  have hb := (abs_le.mp h).2
  simp only [div_eq_mul_inv] at hv hv' he h0 hn hb ⊢
  apply abs_le.mpr
  constructor <;> linarith only [hv,hv',he,h0,hn,hb,ha,hle]

theorem expanded {M p u R a b c d : ℝ} (hm : 0 ≤ M) (hp : 2 ≤ p) (hu : 0 < u)
    (ha : |a-M/u^2| ≤ err M u R)
    (hb : |b-M/u^2| ≤ 12/5*err M u R) (hc : |c-M/u^2| ≤ 12/5*err M u R)
    (hd : |d-M/u^2| ≤ 12/5*err M u R) :
    |a-b/p-c/p+d/p^2-M/(p/(p-1)*u)^2| ≤ err M (p/(p-1)*u) R := by
  have hp0 : 0 < p := by linarith
  let z := M/u^2
  rw [change_density hu hp]
  rw [show a-b/p-c/p+d/p^2-(M/u^2-M/u^2/p-M/u^2/p+M/u^2/p^2) =
    ((a-z)-(b-z)/p)-(c-z)/p+(d-z)/p^2 by dsimp [z]; ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl) ?_)
  rw [abs_div,abs_div,abs_div,abs_of_pos hp0,abs_of_pos (by positivity : 0 < p^2)]
  apply le_trans (add_le_add (add_le_add (add_le_add ha
    (div_le_div_of_nonneg_right hb hp0.le)) (div_le_div_of_nonneg_right hc hp0.le))
    (div_le_div_of_nonneg_right hd (sq_nonneg p)))
  apply le_trans _ (err_next hm hp)
  have hh := err_nn hm u R
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hp hh]

end
end Window.Middle
