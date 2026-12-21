import Window.Transfer
import Window.Edge

namespace Window
open Finset
open scoped Classical

variable {E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]

noncomputable def globalCount (N k : ℕ) := H (2*k^2) (k^2/N) k

/-- A comparison with no division in the coefficient ring. -/
def Compared (N k : ℕ) (C : E) :=
  (k:E)*R N k ≤ C*globalCount N k ∧
  (globalCount N k:E) ≤ C*k*R N k

theorem normalized {N k : ℕ} {C : E} (hk : 0 < k) (hc : 0 ≤ C) (h : Compared N k C) :
    2*(k:E)^2*R N k ≤ 2*C*(2*k+1)*globalCount N k ∧
    (2*(k:E)+1)*globalCount N k ≤ 2*C*(2*k^2)*R N k := by
  have k1 : (1:E) ≤ k := by exact_mod_cast hk
  have kn : (0:E) ≤ k := by positivity
  constructor
  · calc
      _ = 2*(k:E)*(k*R N k) := by ring
      _ ≤ 2*(k:E)*(C*globalCount N k) := mul_le_mul_of_nonneg_left h.1 (by positivity)
      _ = 2*C*(k:E)*globalCount N k := by ring
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ (2*(k:E)+1)*(C*k*R N k) := mul_le_mul_of_nonneg_left h.2 (by positivity)
      _ ≤ (4*(k:E))*(C*k*R N k) := by gcongr; linarith
      _ = _ := by ring

/-- The local and global estimates on pairs imply the comparison for distinct products.
    The estimates themselves are hypotheses, not axioms. -/
theorem table_of_pairs {N k A Z L : ℕ} {δ C : E} (hk : 0 < k) (hn : k < N)
    (hA : 0 < A) (hs : 2*k^2 < (Z+1)^L) (hj : k^2+2*k < (Z+1)^L) (hc : 0 ≤ C)
    (loc : PairBounds (band (k^2/N) k) (oneHit E) A Z (k^2) (2*k) δ C)
    (glob : PairBounds (band (k^2/N) k) (oneHit E) A Z 0 (2*k^2) δ C) :
    Compared N k (3*C*2^L) := by
  have g := band_transfer hA (show 0+2*k^2 < (Z+1)^L by simpa using hs) glob
  have l := band_transfer hA hj loc
  change ((2*k^2:ℕ):E)*δ ≤ 2^L*globalCount N k ∧
    (globalCount N k:E) ≤ C*((2*k^2:ℕ):E)*δ at g
  change ((2*k:ℕ):E)*δ ≤ 2^L*D N k ∧ (D N k:E) ≤ C*((2*k:ℕ):E)*δ at l
  push_cast at g l
  have comp := table_band_comparable hk hn
  have d : (D N k:E) ≤ 3*R N k := by exact_mod_cast comp.1
  have r : (R N k:E) ≤ 2*D N k := by exact_mod_cast comp.2
  constructor
  · calc
      _ ≤ (k:E)*(2*D N k) := by gcongr
      _ ≤ (k:E)*(2*(C*(2*k)*δ)) := by gcongr; exact l.2
      _ = 2*C*(2*(k:E)^2*δ) := by ring
      _ ≤ 2*C*(2^L*globalCount N k) := mul_le_mul_of_nonneg_left g.1 (by positivity)
      _ = 2*C*2^L*globalCount N k := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ C*(2*(k:E)^2)*δ := g.2
      _ = C*k*(2*(k:E)*δ) := by ring
      _ ≤ C*k*(2^L*D N k) := mul_le_mul_of_nonneg_left l.1 (by positivity)
      _ ≤ C*k*(2^L*(3*R N k)) := by gcongr
      _ = _ := by ring

/-- If the band contains 1, its local and global counts are both exact. -/
theorem unit_band {N k : ℕ} (hk : 0 < k) (hN : k^2 < N) :
    D N k = 2*k ∧ globalCount N k = 2*k^2 := by
  have all (x h : ℕ) : (hits x h (k^2/N) k).card = h := by
    unfold hits
    rw [filter_true_of_mem, Nat.card_Ioc, Nat.add_sub_cancel_left]
    exact fun _ _ => ⟨1, by rw [Nat.div_eq_of_lt hN]; omega, hk, one_dvd _⟩
  exact ⟨all _ _,all _ _⟩

theorem unit_comparison {N k : ℕ} (hk : 0 < k) (hN : k^2 < N) :
    Compared N k (3:E) := by
  have hn : k < N := by nlinarith
  have comp := table_band_comparable hk hn
  obtain ⟨d,g⟩ := unit_band hk hN
  have h : k * R N k ≤ 3 * globalCount N k ∧ globalCount N k ≤ 3*k*R N k := by
    rw [g]
    constructor
    · nlinarith [Nat.mul_le_mul_left k (comp.2.trans (show 2*D N k ≤ 2*(2*k) by omega))]
    · nlinarith [Nat.mul_le_mul_left k (show 2*k ≤ 3*R N k by rw [← d]; exact comp.1)]
  unfold Compared
  exact_mod_cast h

end Window
