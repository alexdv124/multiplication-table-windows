import Window.Wide

namespace Window

variable {E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]

/-- A finite initial range of k does not require any restriction on N. -/
theorem bounded_k {N k K : ℕ} (hk : 0 < k) (hn : k < N) (h : k ≤ K) :
    Compared N k ((3+4*K^2 : ℕ):E) := by
  by_cases hN : k^2 < N
  · apply (unit_comparison hk hN).mono
    exact_mod_cast (show 3 ≤ 3+4*K^2 by omega)
  · apply (coarse hk hn).mono
    have := Nat.pow_le_pow_left h 2
    exact_mod_cast (show 4*(N-k) ≤ 3+4*K^2 by omega)

/-- Uniform comparison in both outer regions, without analytic hypotheses. -/
theorem outer_uniform (b : ℕ) :
    ∃ C : E, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N →
      ((N-k)^(b+1) ≤ k^b ∨ k^3 ≤ N^2) → Compared N k C := by
  obtain ⟨c,hc,hnear⟩ := near_uniform (E:=E) b
  let D := ((3+4*((cutoff 2)^2)^2 : ℕ):E)
  refine ⟨max c (max 648 D),hc.trans_le (le_max_left _ _),?_⟩
  intro N k hk hn reg
  rcases reg with hl|hr
  · exact (hnear N k hk hn hl).mono (le_max_left _ _)
  · by_cases h : cutoff 2 ≤ k.sqrt
    · exact (wide_large hn hr h).mono ((le_max_left _ _).trans (le_max_right _ _))
    · have hb : k ≤ (cutoff 2)^2 := by
        rw [sq]
        exact (Nat.sqrt_lt.mp (Nat.lt_of_not_ge h)).le
      exact (bounded_k hk hn hb).mono ((le_max_right _ _).trans (le_max_right _ _))

/-- The analytic task is restricted to the middle region. The integer powers
    pin down the two sieve cutoffs exactly, independent of the weights.
    The final estimate uses (b,d,e) = (960000,1200,240000). -/
def MiddleInput (E : Type*) [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]
    (b d e : ℕ) : Prop :=
  ∃ (C : E) (K : ℕ), 0 ≤ C ∧ ∀ N k : ℕ, K < k → k < N →
    k^b < (N-k)^(b+1) → N^2 < k^3 →
    ∃ (A Z : ℕ) (δ : E), 0 < A ∧ A^d ≤ k^2 ∧ k^2 < (A+1)^d ∧
      Z^e ≤ k^2 ∧ k^2 < (Z+1)^e ∧
      PairBounds (band (k^2/N) k) (oneHit E) A Z (k^2) (2*k) δ C ∧
      PairBounds (band (k^2/N) k) (oneHit E) A Z 0 (2*k^2) δ C

/-- Conditional only on one uniform pair estimate. -/
theorem all_of_middle {b d e : ℕ} (input : MiddleInput E b d e) :
    ∃ C : E, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N → Compared N k C := by
  obtain ⟨c,hc,outer⟩ := outer_uniform (E:=E) b
  obtain ⟨c',K,hc',middle⟩ := input
  let z := ((3+4*(K+2)^2 : ℕ):E)
  refine ⟨max c (max z (3*c'*2^(e*2))),hc.trans_le (le_max_left _ _),?_⟩
  intro N k hk hn
  by_cases h : k ≤ K+2
  · exact (bounded_k hk hn h).mono ((le_max_left _ _).trans (le_max_right _ _))
  by_cases reg : (N-k)^(b+1) ≤ k^b ∨ k^3 ≤ N^2
  · exact (outer N k hk hn reg).mono (le_max_left _ _)
  push Not at reg
  obtain ⟨A,Z,δ,hA,_,_,_,hs,loc,glob⟩ := middle N k (by omega) hn reg.1 reg.2
  have hu : 2*k^2 < (Z+1)^(e*2) := by
    rw [pow_mul]
    nlinarith only [Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0),
      Nat.mul_le_mul_right (k^2) (show 2 ≤ k^2 by nlinarith)]
  have hj : k^2+2*k < (Z+1)^(e*2) := (show k^2+2*k ≤ 2*k^2 by nlinarith).trans_lt hu
  exact (table_of_pairs hk hn hA hu hj hc' loc glob).mono
    ((le_max_right _ _).trans (le_max_right _ _))

/-- The uniform comparison for the multiplication table with denominators cleared. -/
def WindowEstimate (E : Type*) [CommRing E] [LinearOrder E] [IsStrictOrderedRing E] : Prop :=
  ∃ C : E, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N →
    2*(k:E)^2*R N k ≤ C*(2*k+1)*globalCount N k ∧
    (2*(k:E)+1)*globalCount N k ≤ C*(2*k^2)*R N k

theorem estimate_of_middle {b d e : ℕ} (input : MiddleInput E b d e) : WindowEstimate E := by
  obtain ⟨C,hc,h⟩ := all_of_middle input
  exact ⟨2*C,by positivity,fun N k hk hn => normalized hk hc.le (h N k hk hn)⟩

end Window
