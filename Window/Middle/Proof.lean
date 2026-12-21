import Window.Middle.Parameters

import Window.Uniform

namespace Window.Middle
open Finset
noncomputable section

/-- Same weight, same density and same absolute constant for both windows. -/
theorem both_windows {lo k A Z r : ℕ} (g : RangeOK lo k A Z r) :
    PairBounds (band lo k) (oneHit ℝ) A Z (k^2) (2*k)
      (density lo k A Z) 32000000000004 ∧
    PairBounds (band lo k) (oneHit ℝ) A Z 0 (2*k^2)
      (density lo k A Z) 32000000000004 := by
  have hr : 1 ≤ r^23 := Nat.one_le_pow _ _ g.rp
  have hk := g.room
  have hk' : 8 ≤ k := by omega
  have hr' : r ≤ k := (Nat.le_self_pow (by decide : 23 ≠ 0) _).trans (by omega)
  constructor
  · exact pair_bounds g ⟨by omega,by omega,by nlinarith,.inr le_rfl⟩
  · exact pair_bounds g ⟨by nlinarith,by omega,by omega,.inl ⟨rfl,by nlinarith⟩⟩

theorem middle_family {b d e : ℕ} (hd : 300 ≤ d) (he : e = 200*d)
    (hb : 2*e ≤ b+1) : MiddleInput ℝ b d e := by
  refine ⟨32000000000004,4^e,by norm_num,?_⟩
  intro N k h0 hn hw hn'
  have hk : 0 < k := (Nat.zero_le _).trans_lt h0
  obtain ⟨A,hA,ha,ha'⟩ := root_exists (k^2) d (by omega) (by positivity)
  obtain ⟨Z,_,hz,hz'⟩ := root_exists (k^2) e (by omega) (by positivity)
  have g := parameters hn h0 hw hn' hd he hb ha ha' hz hz'
  exact ⟨A,Z,density (k^2/N) k A Z,hA,ha,ha',hz,hz',both_windows g⟩

end
end Window.Middle

namespace Window

/-- The middle-range estimate used in the proof of multiplication_window. -/
theorem middle_input : MiddleInput ℝ 960000 1200 240000 :=
  Middle.middle_family (by decide) (by decide) (by decide)

/-- Uniform order comparison for all 1 ≤ k < N, counting distinct entries. -/
theorem window_estimate : WindowEstimate ℝ :=
  estimate_of_middle middle_input

theorem all_windows :
    ∃ C : ℝ, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N →
    2*(k:ℝ)^2*R N k ≤ C*(2*k+1)*globalCount N k ∧
    (2*(k:ℝ)+1)*globalCount N k ≤ C*(2*k^2)*R N k :=
  window_estimate

end Window
