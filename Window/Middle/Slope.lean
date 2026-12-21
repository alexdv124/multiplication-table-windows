import Window.Middle.Saw

namespace Window.Middle
open Finset
noncomputable section

def val (T : ℝ) (i : ℕ) := T / i
def slope (T : ℝ) (i : ℕ) := T / (i:ℝ)^2
def resonance (r : ℕ) (T : ℝ) (i : ℕ) :=
  ∃ q : ℕ, 0 < q ∧ q ≤ r ∧ ∃ p : ℤ, |(q:ℝ)*slope T i - p| < 1/(r:ℝ)^8

private theorem curvature {T x j q : ℝ} (ht : 0 ≤ T) (hx : 0 < x)
    (hj : 0 ≤ j) (hq : 0 ≤ q) :
    |T/(x+(j+q)) - T/(x+j) + q*(T/x^2)| ≤ 2*q*T*(j+q)/x^3 := by
  have h0 : 0 < x+j := by positivity
  have h1 : 0 < x+(j+q) := by positivity
  let y := x+(j+q)
  have hxy : x ≤ y := by unfold y; linarith
  have hyy : x+j ≤ y := by unfold y; linarith
  have he : T/(x+(j+q)) - T/(x+j) + q*(T/x^2) =
      q*T/x^2 - q*T/((x+j)*(x+(j+q))) := by field_simp; ring
  rw [he,abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [sq];gcongr; linarith)))]
  have hlo : q*T/(y*y) ≤ q*T/((x+j)*(x+(j+q))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hyy h1.le)
  apply le_trans (sub_le_sub_left hlo _)
  have hy : 0 < y := h1
  rw [show j+q = y-x by dsimp [y]; ring]
  field_simp
  have hu : 0 ≤ q*T*(y-x)*(y-x)*(2*y+x) := by
    have := sub_nonneg.mpr hxy
    positivity
  linarith only [hu]

private theorem change_bound {T x j q r k : ℝ}
    (hr : 1 ≤ r) (hk : 8*r^23 ≤ k)
    (hx : k ≤ x*r) (hT : 0 ≤ T) (ht : T ≤ 2*k^2)
    (hj : 0 ≤ j) (hju : j ≤ r^10) (hq : 0 ≤ q) (hqu : q ≤ r) :
    r * |T/(x+(j+q)) - T/(x+j) + q*(T/x^2)| ≤ 1/r^8 := by
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hx0 : 0 < x := pos_of_mul_pos_left (hk0.trans_le hx) hr0.le
  have hsum : j+q ≤ 2*r^10 := by
    have he : r^1 ≤ r^10 := pow_le_pow_right₀ hr (by decide)
    rw [pow_one] at he
    linarith
  calc
    _ ≤ r*(2*q*T*(j+q)/x^3) := mul_le_mul_of_nonneg_left (curvature hT hx0 hj hq) hr0.le
    _ ≤ r*(2*r*(2*k^2)*(2*r^10)/x^3) := by gcongr
    _ ≤ r*(2*r*(2*k^2)*(2*r^10)/(k/r)^3) := by
      have hlo : k/r ≤ x := (div_le_iff₀ hr0).mpr hx
      gcongr
    _ = 8*r^15/k := by field_simp; ring
    _ ≤ _ := by field_simp; linarith only [hk]


theorem away {r k i : ℕ} {T : ℝ}
    (hr : 1 ≤ r) (hk : 8*r^23 ≤ k) (hx : k ≤ i*r) (hT : 0 ≤ T) (ht : T ≤ 2*(k:ℝ)^2)
    (h : ¬ resonance r T i) :
    (r:ℝ)*|∑ j ∈ range (r^10), saw (val T (i+j))| ≤ 9*((r^10:ℕ):ℝ) := by
  obtain ⟨q,hq,hqu,hp⟩ := Real.exists_nat_abs_mul_sub_round_le (slope T i) (show 0 < r from hr)
  let p := round ((q:ℝ)*slope T i)
  let t := (p:ℝ) - q*slope T i
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hb : |t| = |(q:ℝ)*slope T i - p| := abs_sub_comm _ _
  have hlo : 1/(r:ℝ)^8 ≤ |t| := by
    rw [hb]
    exact le_of_not_gt (fun hh => h ⟨q,hq,hqu,p,hh⟩)
  have hu : (r:ℝ)*|t| ≤ 1 := by
    rw [hb,mul_comm]
    apply (le_div_iff₀ hr0).mp
    exact hp.trans (by gcongr; linarith)
  have hsz : (r:ℝ)*q ≤ ((r^10:ℕ):ℝ)*|t| := by
    push_cast
    calc
      _ ≤ (r:ℝ)*r := by gcongr
      _ = (r:ℝ)^10 * (1/(r:ℝ)^8) := by field_simp
      _ ≤ _ := by gcongr
  refine regular_block (fun j => val T (i+j)) p hr' hu (lt_of_lt_of_le (by positivity) hlo) hsz ?_
  intro j hj
  have h1 := change_bound (x:=i) (k:=k) (q:=q) (j:=j) hr' (by exact_mod_cast hk)
    (by exact_mod_cast hx) hT ht (by positivity) (by exact_mod_cast (mem_range.mp hj).le)
    (by positivity) (by exact_mod_cast hqu)
  apply le_trans _ (h1.trans hlo)
  simp only [val,t,slope,Nat.cast_add]
  exact le_of_eq (by congr 2; ring)

theorem slope_lower {T k r x y : ℝ} (hr : 0 < r) (hk : 0 < k)
    (ht : k^2 ≤ T*r) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ k) :
    y-x ≤ r*k*(T/x^2-T/y^2) := by
  have hy0 := hx.trans_le hxy
  have ht0 : 0 < T := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) hr.le
  have e : (y-x)*(x^2*y^2) ≤ (y-x)*(T*r*k*(y+x)) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
    calc
      _ = x^2*y*y := by ring
      _ ≤ (T*r)*k*(y+x) := by
        have hh : x^2 ≤ T*r := (pow_le_pow_left₀ hx.le (hxy.trans hy) _).trans ht
        gcongr; linarith
  field_simp
  linarith only [e]

end
end Window.Middle
