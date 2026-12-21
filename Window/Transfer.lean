import Window.Weights
import Window.Compare

namespace Window
open Finset
open scoped Classical

variable {ι E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]
variable (I : ι → ℕ → Prop) (f : Weight ι E)

/-- The terms of the pair sum over a single integer. -/
noncomputable def mass (P : ℕ → ℕ → Prop) (m : ℕ) :=
  ∑ a ∈ m.divisors, if P a (m/a) then pairWeight I f a (m/a) else 0

noncomputable def total (P : ℕ → ℕ → Prop) (x h : ℕ) :=
  ∑ m ∈ Ioc x (x+h), mass I f P m

theorem score_le_mass {A Z m : ℕ} (hA : 0 < A) (hm : 0 < m) :
    score I f m ≤ mass I f (Allowed A Z) m := by
  obtain ⟨a,ha,h⟩ := split_exists Z hA hm
  have hd := (Nat.mem_divisors.mp ha).1
  have hw := (pair_sandwich I f (Nat.pos_of_mem_divisors ha)
    (Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_mem_divisors ha))).1
  rw [Nat.mul_div_cancel' hd] at hw
  refine le_trans ?_ (single_le_sum ?_ ha)
  · simpa only [ite_eq_left h] using hw
  · intro j _
    split
    · exact sum_nonneg fun _ _ => f.nonneg _
    · exact le_rfl

theorem mass_le_score {A Z L m : ℕ} (hm : 0 < m) (hs : m < (Z+1)^L) :
    mass I f (Full A Z) m ≤ (2:E)^L * score I f m := by
  unfold mass
  by_cases ex : ∃ a ∈ m.divisors, Full A Z a (m/a)
  · obtain ⟨a,ha,h⟩ := ex
    have hd := (Nat.mem_divisors.mp ha).1
    rw [sum_eq_single_of_mem a ha, ite_eq_left h]
    · have hb := Nat.div_pos (Nat.le_of_dvd hm hd) (Nat.pos_of_mem_divisors ha)
      have hdiv := rough_divisors hb h.2.2 ((Nat.div_le_self m a).trans_lt hs)
      have hw := (pair_sandwich I f (Nat.pos_of_mem_divisors ha) hb).2
      rw [Nat.mul_div_cancel' hd] at hw
      exact hw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv) (f.nonneg _))
    · intro b hb hne
      exact ite_eq_right fun he => hne (full_unique (Nat.mem_divisors.mp hb).1 hd he h)
  · rw [sum_eq_zero (fun a ha => ite_eq_right fun hh => ex ⟨a,ha,hh⟩)]
    exact mul_nonneg (by positivity) (f.nonneg _)

theorem total_sandwich {A Z L x h : ℕ} (hA : 0 < A) (hs : x+h < (Z+1)^L) :
    total I f (Full A Z) x h ≤ (2:E)^L * ∑ m ∈ Ioc x (x+h), score I f m ∧
    ∑ m ∈ Ioc x (x+h), score I f m ≤ total I f (Allowed A Z) x h := by
  rw [mul_sum]
  exact ⟨sum_le_sum fun _ hm => mass_le_score I f (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)
    ((mem_Ioc.mp hm).2.trans_lt hs), sum_le_sum fun _ hm =>
    score_le_mass I f hA (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)⟩

/-- Analytic input, stated separately. The same density must work for both intervals. -/
def PairBounds (A Z x h : ℕ) (δ C : E) : Prop :=
  (h:E) * δ ≤ total I f (Full A Z) x h ∧
  total I f (Allowed A Z) x h ≤ C * h * δ

theorem transfer {A Z L x h : ℕ} {δ C : E}
    (hA : 0 < A) (hs : x+h < (Z+1)^L) (est : PairBounds I f A Z x h δ C) :
    (h:E)*δ ≤ (2:E)^L * ∑ m ∈ Ioc x (x+h), score I f m ∧
    ∑ m ∈ Ioc x (x+h), score I f m ≤ C*h*δ := by
  have hpair := total_sandwich I f hA hs
  exact ⟨est.1.trans hpair.1, hpair.2.trans est.2⟩

theorem band_transfer {A Z L x h lo hi : ℕ} {δ C : E}
    (hA : 0 < A) (hs : x+h < (Z+1)^L)
    (est : PairBounds (band lo hi) (oneHit E) A Z x h δ C) :
    (h:E)*δ ≤ (2:E)^L * (hits x h lo hi).card ∧
    ((hits x h lo hi).card : E) ≤ C*h*δ := by
  simpa only [sum_hits] using transfer _ _ hA hs est

end Window
