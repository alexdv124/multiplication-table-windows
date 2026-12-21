import Window.Factors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Window
open Finset
open scoped Classical

/-- Coordinate sets may overlap. No hypothesis of coprimality enters this module. -/
noncomputable def counts {ι : Type*} (I : ι → ℕ → Prop) (a u : ℕ) (i : ι) :=
  (a.divisors.filter (fun s => I i (s*u))).card

structure Weight (ι E : Type*) [CommRing E] [LinearOrder E] [IsStrictOrderedRing E] where
  val : (ι → ℕ) → E
  nonneg : ∀ v, 0 ≤ val v
  mono : Monotone val
  zero : val (fun _ => 0) = 0
  subadd : ∀ v w, val (fun i => v i + w i) ≤ val v + val w

variable {ι E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]
variable (I : ι → ℕ → Prop) (f : Weight ι E)

noncomputable def score (m : ℕ) := f.val (counts I m 1)
noncomputable def pairWeight (a b : ℕ) := ∑ u ∈ b.divisors, f.val (counts I a u)

theorem Weight.sum_le (S : Finset ℕ) (v : ℕ → ι → ℕ) :
    f.val (fun i => ∑ u ∈ S, v u i) ≤ ∑ u ∈ S, f.val (v u) := by
  induction S using Finset.induction_on with
  | empty => simp [f.zero]
  | @insert u S h ih =>
    simp only [sum_insert h]
    exact (f.subadd _ _).trans (add_le_add le_rfl ih)

theorem counts_inject {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : u ∣ b) :
    counts I a u ≤ counts I (a*b) 1 := by
  intro i
  refine card_le_card_of_injOn (fun s => s*u) ?_ ?_
  · intro s hs
    obtain ⟨hd,hI⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.mem_divisors.mp hd).1 hu, (Nat.mul_pos ha hb).ne'⟩, by simpa using hI⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hu hb) e

theorem counts_cover {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : ι) :
    counts I (a*b) 1 i ≤ ∑ u ∈ b.divisors, counts I a u i := by
  let F := fun u => a.divisors.filter (fun s => I i (s*u))
  have hs : (a*b).divisors.filter (fun s => I i (s*1)) ⊆
      b.divisors.biUnion (fun u => (F u).image (· * u)) := by
    intro d hd
    obtain ⟨hm,hI⟩ := mem_filter.mp hd
    obtain ⟨s,u,hs,hu,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hm).1
    exact mem_biUnion.mpr ⟨u, Nat.mem_divisors.mpr ⟨hu,hb.ne'⟩,
      mem_image.mpr ⟨s,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hs,ha.ne'⟩, by simpa using hI⟩,rfl⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem pair_sandwich {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    score I f (a*b) ≤ pairWeight I f a b ∧
    pairWeight I f a b ≤ (b.divisors.card : E) * score I f (a*b) := by
  constructor
  · exact (f.mono (counts_cover I ha hb)).trans (f.sum_le _ (counts I a))
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => f.mono (counts_inject I ha hb (Nat.mem_divisors.mp hu).1)

def band (lo hi : ℕ) (_ : Unit) (d : ℕ) := lo < d ∧ d ≤ hi

def oneHit (E : Type*) [CommRing E] [LinearOrder E] [IsStrictOrderedRing E] :
    Weight Unit E where
  val v := if v () = 0 then 0 else 1
  nonneg _ := by split <;> simp
  mono := by
    intro v w h
    have := h ()
    by_cases hv : v () = 0
    · simp only [hv, ite_true]; split <;> simp
    · have hw : w () ≠ 0 := (lt_of_lt_of_le (Nat.pos_of_ne_zero hv) this).ne'
      simp [hv,hw]
  zero := by simp
  subadd := by
    intro v w
    by_cases hv : v () = 0 <;> by_cases hw : w () = 0 <;> simp [hv,hw]

theorem score_oneHit {m : ℕ} (lo hi : ℕ) (hm : 0 < m) :
    score (band lo hi) (oneHit E) m = if inBand lo hi m then 1 else 0 := by
  have e : counts (band lo hi) m 1 () ≠ 0 ↔ inBand lo hi m := by
    rw [counts, ← Nat.pos_iff_ne_zero, card_pos]
    simp only [Finset.Nonempty, mem_filter, Nat.mem_divisors, hm.ne', ne_eq, not_false_eq_true,
      and_true, band, mul_one, inBand]
    exact ⟨fun ⟨d,hd,hl,hu⟩ => ⟨d,hl,hu,hd⟩, fun ⟨d,hl,hu,hd⟩ => ⟨d,hd,hl,hu⟩⟩
  simp only [score, oneHit, ← e, ne_eq, ite_not]

theorem sum_hits (x h lo hi : ℕ) :
    ∑ m ∈ Ioc x (x+h), score (band lo hi) (oneHit E) m = ((hits x h lo hi).card : E) := by
  unfold hits
  rw [← sum_boole]
  exact sum_congr rfl fun m hm => score_oneHit lo hi (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)

end Window
