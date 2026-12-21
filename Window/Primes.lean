import Window.Overlap
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Bounds

namespace Window
open Finset
open scoped Classical

def tags (n t w : ℕ) := (n.choose t).primeFactors.filter (fun p => 2*w < p)
def cutoff (b : ℕ) := 8*(b+1)*(2^(32*(b+1))+1)

/-- A quantitative elementary bound for the small primes. -/
theorem few_primes {w b : ℕ} (hw : cutoff b ≤ w) :
    4*(b+1)*(2*w).primesLE.card ≤ w := by
  let q := 2^(32*(b+1))
  let P := (2*w).primesLE
  let S := P.filter (q < ·)
  have h1 : q^S.card ≤ 4^(2*w) := by
    calc
      _ = ∏ _p ∈ S, q := (prod_const _).symm
      _ ≤ ∏ p ∈ S, p := prod_le_prod fun _ hp => (mem_filter.mp hp).2.le
      _ ≤ ∏ p ∈ P, p := prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        (fun _ hp _ => (Nat.mem_primesLE.mp hp).2.pos)
      _ ≤ _ := primorial_le_four_pow _
  have h2 : 32*(b+1)*S.card ≤ 2*(2*w) := by
    apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
    rw [pow_mul, pow_mul 2 2]
    exact h1
  have hs : P ⊆ S ∪ range (q+1) := by
    intro p hp
    by_cases h : q < p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have hcard := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hcard
  change 8*(b+1)*(q+1) ≤ w at hw
  change 4*(b+1)*P.card ≤ w
  nlinarith only [hw,h2,Nat.mul_le_mul_left (b+1) hcard]

/-- Lower bound on distinct prime factors from a factorial quotient. -/
theorem choose_factors {b n t : ℕ} (hn : 1 < n) (ht : 2*t ≤ n)
    (h : (2*t)^(b+1) ≤ n^b) :
    t ≤ (b+1)*(n.choose t).primeFactors.card := by
  let r := (n.choose t).primeFactors.card
  have h1 : n.choose t ≤ n^r := by
    calc
      _ = ∏ p ∈ (n.choose t).primeFactors, p^(n.choose t).factorization p :=
        Nat.prod_primeFactors_pow_factorization (Nat.choose_pos (by omega)).ne'
      _ ≤ ∏ _p ∈ (n.choose t).primeFactors, n :=
        prod_le_prod fun _ _ => Nat.pow_factorization_choose_le (by omega)
      _ = _ := prod_const _
  have h2 : n^t ≤ (2*t)^t * n^r := by
    calc
      _ ≤ (2*(n+1-t))^t := Nat.pow_le_pow_left (by omega) _
      _ = 2^t * (n+1-t)^t := mul_pow _ _ _
      _ ≤ 2^t * n.descFactorial t := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ = 2^t * (t.factorial * n.choose t) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 2^t * (t^t * n^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.factorial_le_pow _) h1)
      _ = _ := by rw [mul_pow,mul_assoc]
  have h3 : (b+1)*t ≤ b*t+(b+1)*r := by
    apply (Nat.pow_le_pow_iff_right hn).mp
    calc
      _ = (n^t)^(b+1) := by rw [← pow_mul, mul_comm]
      _ ≤ ((2*t)^t * n^r)^(b+1) := Nat.pow_le_pow_left h2 _
      _ = ((2*t)^(b+1))^t * (n^r)^(b+1) := by
        rw [mul_pow,← pow_mul, ← pow_mul (2*t), Nat.mul_comm t]
      _ ≤ (n^b)^t * (n^r)^(b+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add,Nat.mul_comm r]
  change t ≤ (b+1)*r
  nlinarith only [h3]

theorem many_tags {b n t w : ℕ} (hn : 1 < n) (ht : 2*t ≤ n) (hw : cutoff b ≤ w)
    (htw : w ≤ 2*t) (h : (2*t)^(b+1) ≤ n^b) :
    w ≤ 4*(b+1)*(tags n t w).card := by
  have h1 := choose_factors hn ht h
  have sub : (n.choose t).primeFactors ⊆ tags n t w ∪ (2*w).primesLE := by
    intro p hp
    rcases lt_or_ge (2*w) p with hh | hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hh⟩)
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨hh,(Nat.mem_primeFactors.mp hp).1⟩)
  have h2 := (card_le_card sub).trans (card_union_le _ _)
  nlinarith only [h1,htw,few_primes hw,Nat.mul_le_mul_left (b+1) h2]

end Window
