import Window.Statement
import Window.Uniform
import Window.Sieve

namespace Window

variable {E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]

/-- The uniform comparison holds unconditionally on both outer ranges.
    The constant is independent of k and N, for every fixed b. -/
theorem outer_estimate (b : ℕ) :
    ∃ C : E, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N →
      ((N-k)^(b+1) ≤ k^b ∨ k^3 ≤ N^2) →
      2*(k:E)^2*R N k ≤ C*(2*k+1)*globalCount N k ∧
      (2*(k:E)+1)*globalCount N k ≤ C*(2*k^2)*R N k := by
  obtain ⟨C,hc,h⟩ := outer_uniform (E:=E) b
  exact ⟨2*C,by positivity,fun N k hk hn reg => normalized hk hc.le (h N k hk hn reg)⟩

/-- Analytic target involving just signed block polynomials and divisor weights. -/
def MiddleSieve (E : Type*) [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]
    (b d e : ℕ) : Prop :=
  ∃ (C : E) (K : ℕ), 0 ≤ C ∧ ∀ N k : ℕ, K < k → k < N →
    k^b < (N-k)^(b+1) → N^2 < k^3 →
    ∃ (A Z : ℕ) (δ : E), 0 < A ∧ A^d ≤ k^2 ∧ k^2 < (A+1)^d ∧
      Z^e ≤ k^2 ∧ k^2 < (Z+1)^e ∧
      SieveBounds (band (k^2/N) k) (oneHit E) A Z (k^2) (2*k) δ C ∧
      SieveBounds (band (k^2/N) k) (oneHit E) A Z 0 (2*k^2) δ C

theorem middle_of_sieve {b d e : ℕ} (h : MiddleSieve E b d e) : MiddleInput E b d e := by
  obtain ⟨C,K,hc,est⟩ := h
  refine ⟨C,K,hc,?_⟩
  intro N k hk hn h1 h2
  obtain ⟨A,Z,δ,hA,h3,h4,h5,h6,loc,glob⟩ := est N k hk hn h1 h2
  exact ⟨A,Z,δ,hA,h3,h4,h5,h6,pairs_of_sieve _ _ loc,pairs_of_sieve _ _ glob⟩

/-- An alternative sufficient condition for the full range. The main proof uses middle_input. -/
theorem estimate_of_sieve {b d e : ℕ} (h : MiddleSieve E b d e) : WindowEstimate E :=
  estimate_of_middle (middle_of_sieve h)

end Window
