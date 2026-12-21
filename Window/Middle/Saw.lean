import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Window.Middle
open Finset
noncomputable section

def saw (x : ℝ) := 1 - 2 * Int.fract x
def arc (x : ℝ) := Int.fract x * (1 - Int.fract x)

theorem saw_le (x : ℝ) : |saw x| ≤ 1 := by
  unfold saw
  exact abs_le.mpr (by constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x])

theorem arc_le (x : ℝ) : |arc x| ≤ 1 := by
  have h := Int.fract_nonneg x
  have hl := Int.fract_lt_one x
  unfold arc
  rw [abs_of_nonneg (mul_nonneg h (by linarith))]
  nlinarith

private theorem arc_major (x y : ℝ) : (y-⌊x⌋) * (1-(y-⌊x⌋)) ≤ arc y := by
  by_cases he : ⌊x⌋ = ⌊y⌋
  · rw [he,Int.self_sub_floor]; exact le_rfl
  have nn : 0 ≤ arc y := mul_nonneg (Int.fract_nonneg y) (sub_nonneg.mpr (Int.fract_lt_one y).le)
  apply le_trans _ nn
  rcases lt_or_gt_of_ne he with h|h
  · have ha : (⌊x⌋:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast h
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [Int.floor_le y]) (by linarith [Int.floor_le y])
  · have ha : (⌊y⌋:ℝ)+1 ≤ ⌊x⌋ := by exact_mod_cast h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Int.lt_floor_add_one y])
      (by linarith [Int.lt_floor_add_one y])

private theorem supporting (x y : ℝ) :
    (y-x) * saw x ≤ arc y - arc x + (y-x)^2 := by
  have he := arc_major x y
  unfold saw arc
  unfold arc at he
  rw [← Int.self_sub_floor]
  linarith only [he]

/-- A two-sided inequality with different evaluation points is valid even
    at a jump of the fractional part. The integer p cancels in both weights. -/
theorem chord {x y t R : ℝ} (p : ℤ) (hr : 1 ≤ R) (ht : R * |t| ≤ 1)
    (he : R * |y + p - x - t| ≤ |t|) :
    R * (t*saw x - (arc y - arc x)) ≤ 5*|t| ∧
    R * ((arc y - arc x) - t*saw y) ≤ 5*|t| := by
  let d := y + (p:ℝ) - x
  have h1 : |d - t| ≤ |t| := (le_mul_of_one_le_left (abs_nonneg _) hr).trans he
  have h2 : |d| ≤ 2*|t| := by linarith [abs_sub_abs_le_abs_sub d t]
  have h3 : R * d^2 ≤ 4*|t| := by
    calc
      _ = R*|d| * |d| := by rw [mul_assoc,← sq,sq_abs]
      _ ≤ R*(2*|t|)*(2*|t|) := by gcongr
      _ = 4*(R*|t|)*|t| := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg t)]
  have h4 (z : ℝ) : |R*((d-t)*saw z)| ≤ |t| := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ R by linarith),← mul_assoc]
    exact (mul_le_mul (show R*|d-t| ≤ |t| from he) (saw_le _) (abs_nonneg _) (abs_nonneg _)).trans
      (by simp)
  have a := supporting x (y+p)
  have b := supporting (y+p) x
  rw [show x-(y+(p:ℝ)) = -d by dsimp [d]; ring,neg_sq] at b
  have ha : arc (y+p) = arc y := by simp [arc]
  have hb : saw (y+p) = saw y := by simp [saw]
  rw [ha] at a
  rw [ha,hb] at b
  change d*saw x ≤ arc y - arc x + d^2 at a
  have hn : 0 ≤ R := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a hn,h3,(abs_le.mp (h4 x)).1]
  · linarith only [mul_le_mul_of_nonneg_left b hn,h3,(abs_le.mp (h4 y)).2]

theorem sum_cap {N : ℕ} {f : ℕ → ℝ} {c : ℝ} (h : ∀ i ∈ range N, f i ≤ c) :
    ∑ i ∈ range N, f i ≤ N*c :=
  (sum_le_sum h).trans (by simp [nsmul_eq_mul])

theorem shift (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (q B : ℕ) :
    |(∑ i ∈ range B, f (i+q)) - ∑ i ∈ range B, f i| ≤ 2*q := by
  have e := sum_range_add f q B
  rw [add_comm q B,sum_range_add f B q] at e
  simp only [Nat.add_comm q] at e
  have b (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) : |∑ i ∈ range q, g i| ≤ q := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_cap (fun i _ => hg i)).trans (by simp))
  have h1 := abs_le.mp (b f hf)
  have h2 := abs_le.mp (b (fun i => f (B+i)) (fun _ => hf _))
  apply abs_le.mpr
  constructor <;> linarith

theorem regular_block (f : ℕ → ℝ) {B q : ℕ} {R t : ℝ} (p : ℤ) (hr : 1 ≤ R)
    (ht : R * |t| ≤ 1) (ht0 : 0 < |t|) (hQ : R*q ≤ B*|t|)
    (he : ∀ i ∈ range B, R * |f (i+q) + p - f i - t| ≤ |t|) :
    R*|∑ i ∈ range B, saw (f i)| ≤ 9*B := by
  have h (i) (hi : i ∈ range B) := chord p hr ht (he i hi)
  have u := sum_cap (fun i hi => (h i hi).1)
  have l := sum_cap (fun i hi => (h i hi).2)
  simp only [← mul_sum,sum_sub_distrib] at u l
  have hn : 0 ≤ R := by linarith
  have ha := abs_le.mp (shift (fun i => arc (f i)) (fun i => arc_le _) q B)
  have hs := shift (fun i => saw (f i)) (fun i => saw_le _) q B
  have he' := abs_le.mp (show |R*(t*((∑ i ∈ range B, saw (f (i+q))) -
      ∑ i ∈ range B, saw (f i)))| ≤ 2*R*q from by
    rw [abs_mul,abs_mul,abs_of_nonneg hn,← mul_assoc]
    calc
      _ ≤ 1*(2*(q:ℝ)) := mul_le_mul ht hs (abs_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) q)])
  apply le_of_mul_le_mul_right _ ht0
  rw [mul_assoc,← abs_mul,← abs_of_nonneg hn,← abs_mul]
  apply abs_le.mpr
  constructor
  · linarith only [l,he'.2,hQ,mul_le_mul_of_nonneg_left ha.1 hn, mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) B) (abs_nonneg t)]
  · linarith only [u,hQ,mul_le_mul_of_nonneg_left ha.2 hn,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (abs_nonneg t)]

end
end Window.Middle
