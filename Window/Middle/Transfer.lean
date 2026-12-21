import Window.Middle.Tail

namespace Window.Middle
open Finset
noncomputable section


open scoped Classical
variable {lo k A Z r x h a : ℕ}

/-- The same density is used for the translated and initial intervals. -/
def density (lo k A Z : ℕ) := density0 lo k A Z / 2

theorem boxed (g : RangeOK lo k A Z r) (hj : WindowRange k r x h)
    (ha : a ∈ small A Z) {n : ℕ} (hn : n ≤ Z) :
    (h:ℝ)*wt lo k a * V n / 2 ≤ box ⟨lo,k,a,x,h⟩ n.primesLE 1 1 ∧
    box ⟨lo,k,a,x,h⟩ n.primesLE 1 1 ≤ 2*((h:ℝ)*wt lo k a * V n) := by
  obtain ⟨ha0,ha'⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  have hm : 0 ≤ main lo k a h := mul_nonneg (by positivity) (harmonic_nn _ _ _)
  have he := root_range hm g.z hn (start g hj ha0 ha')
  rw [show (h:ℝ)*wt lo k a * V n = main lo k a h / (U n.primesLE)^2 by
    unfold main wt V; ring]
  exact he

theorem pair_bounds (g : RangeOK lo k A Z r) (hj : WindowRange k r x h) :
    PairBounds (band lo k) (oneHit ℝ) A Z x h (density lo k A Z) 32000000000004 := by
  constructor
  · rw [reindex (fun _ => Z.primesLE) (full_free A Z)]
    calc
      _ = ∑ a ∈ small A Z, (h:ℝ) * wt lo k a * V Z / 2 := by
        simp only [density,density0,mass0,div_eq_mul_inv,mul_sum,← sum_mul]
        simp only [← mul_sum]
        ring
      _ ≤ _ := sum_le_sum fun a ha => (boxed g hj ha le_rfl).1
  · rw [reindex (forbidden A Z) (allowed_free A Z)]
    calc
      _ ≤ ∑ a ∈ small A Z, 2*((h:ℝ)*wt lo k a*V (cut A Z a)) := by
        apply sum_le_sum
        intro a ha
        rw [forbidden_eq]
        exact (boxed g hj ha (cut_le _ _ _)).2
      _ = 2*(h:ℝ)*∑ a ∈ small A Z, wt lo k a*V (cut A Z a) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2*(h:ℝ)*(8000000000001*density0 lo k A Z) :=
        mul_le_mul_of_nonneg_left (tail_compare g) (by positivity)
      _ = _ := by unfold density; ring

end
end Window.Middle
