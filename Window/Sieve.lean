import Window.Bonferroni
import Window.Transfer

namespace Window
open Finset
open scoped Classical

/-- The upper sieve excludes all primes through Z before the stopping range.
    After the cut it only excludes primes strictly below a prime factor of a. -/
noncomputable def forbidden (A Z a : ℕ) :=
  Z.primesLE.filter (fun q => a*Z ≤ A ∨ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ q < p)

theorem full_free (A Z a b : ℕ) :
    Full A Z a b ↔ a ≤ A ∧ Smooth Z a ∧ free Z.primesLE b := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h p hp hd
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact (not_lt.mpr hle) (h p hp hd)
  · intro h p hp hd
    exact lt_of_not_ge fun hn => h p (Nat.mem_primesLE.mpr ⟨hn,hp⟩) hd

theorem allowed_free (A Z a b : ℕ) :
    Allowed A Z a b ↔ a ≤ A ∧ Smooth Z a ∧ free (forbidden A Z a) b := by
  refine and_congr_right fun _ => and_congr_right fun hs => ?_
  constructor
  · intro h q hq hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨hle,hq⟩ := Nat.mem_primesLE.mp h1
    rcases h with hr | ⟨hcut,hord⟩
    · exact (not_lt.mpr hle) (hr q hq hd)
    · obtain ⟨p,hp,hpd,hlt⟩ := h2.resolve_left (not_le.mpr hcut)
      exact (not_le.mpr hlt) (hord p q hp hpd hq hd)
  · intro h
    rcases le_or_gt (a*Z) A with hcut | hcut
    · left
      intro p hp hd
      exact lt_of_not_ge fun hl =>
        h p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hl,hp⟩,.inl hcut⟩) hd
    · right
      refine ⟨hcut,?_⟩
      intro p q hp hpd hq hqd
      by_contra! hlt
      exact h q (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hlt.le.trans (hs p hp hpd),hq⟩,
        .inr ⟨p,hp,hpd,hlt⟩⟩) hqd

variable {ι E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]
variable (I : ι → ℕ → Prop) (f : Weight ι E)

/-- Sum the signed polynomial with the actual multiplicity weight of each split. -/
noncomputable def polySum (A Z : ℕ) (Q : ℕ → Finset ℕ) (index : ℕ → ℕ → ℕ)
    (P : Finset ℕ → (ℕ → ℕ) → ℤ) (x h : ℕ) : E :=
  ∑ m ∈ Ioc x (x+h), ∑ a ∈ m.divisors, if a ≤ A ∧ Smooth Z a then
    (poly P (Q a) (index a) (m/a) : E) * pairWeight I f a (m/a) else 0

theorem poly_bound {A Z : ℕ} (Q : ℕ → Finset ℕ) (index : ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → Prop) (hf : ∀ a b, F a b ↔ a ≤ A ∧ Smooth Z a ∧ free (Q a) b)
    (x h : ℕ) :
    polySum I f A Z Q index loPoly x h ≤ total I f F x h ∧
    total I f F x h ≤ polySum I f A Z Q index hiPoly x h := by
  have aux (m a : ℕ) :
      (if a ≤ A ∧ Smooth Z a then
        (poly loPoly (Q a) (index a) (m/a) : E) * pairWeight I f a (m/a) else 0) ≤
      (if F a (m/a) then pairWeight I f a (m/a) else 0) ∧
      (if F a (m/a) then pairWeight I f a (m/a) else 0) ≤
      (if a ≤ A ∧ Smooth Z a then
        (poly hiPoly (Q a) (index a) (m/a) : E) * pairWeight I f a (m/a) else 0) := by
    by_cases ha : a ≤ A ∧ Smooth Z a
    · have hw : 0 ≤ pairWeight I f a (m/a) := sum_nonneg fun _ _ => f.nonneg _
      have he := sieve_at (Q a) (index a) (m/a)
      have ht : (poly loPoly (Q a) (index a) (m/a) : E) ≤
          (if free (Q a) (m/a) then 1 else 0) ∧
          (if free (Q a) (m/a) then (1:E) else 0) ≤ (poly hiPoly (Q a) (index a) (m/a) : E) := by
        split_ifs at he ⊢ <;> exact_mod_cast he
      simp only [hf,ha.1,ha.2,true_and,ite_true]
      simpa only [ite_mul,one_mul,zero_mul] using And.intro
        (mul_le_mul_of_nonneg_right ht.1 hw) (mul_le_mul_of_nonneg_right ht.2 hw)
    · have hn : ¬F a (m/a) := fun h => ha ⟨((hf _ _).mp h).1,((hf _ _).mp h).2.1⟩
      simp only [ite_eq_right ha,ite_eq_right hn,le_refl,and_self]
  exact ⟨sum_le_sum fun m _ => sum_le_sum fun a _ => (aux m a).1,
         sum_le_sum fun m _ => sum_le_sum fun a _ => (aux m a).2⟩

/-- A sufficient pair estimate involving only explicit polynomials on block counts.
    The two assignments of primes to blocks may differ and may depend on a. -/
def SieveBounds (A Z x h : ℕ) (δ C : E) : Prop :=
  ∃ il iu : ℕ → ℕ → ℕ,
    (h:E)*δ ≤ polySum I f A Z (fun _ => Z.primesLE) il loPoly x h ∧
    polySum I f A Z (forbidden A Z) iu hiPoly x h ≤ C*h*δ

theorem pairs_of_sieve {A Z x h : ℕ} {δ C : E} (hS : SieveBounds I f A Z x h δ C) :
    PairBounds I f A Z x h δ C := by
  obtain ⟨il,iu,hl,hu⟩ := hS
  exact ⟨hl.trans (poly_bound I f _ il (Full A Z) (full_free A Z) x h).1,
    (poly_bound I f _ iu (Allowed A Z) (allowed_free A Z) x h).2.trans hu⟩

end Window
