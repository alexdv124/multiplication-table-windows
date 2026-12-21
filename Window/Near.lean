import Window.Incidence

namespace Window
open Finset
open scoped Classical

/-- Explicit estimates on both sides of the window for wide enough tails. -/
theorem near_estimates {N k w b : ℕ} (e : N = k+w) (hk : 1 < k) (hw0 : 0 < w)
    (hw : 2*w ≤ k) (hs : N ≤ w^2) (hc : cutoff b ≤ w) (hb : (2*w)^(b+1) ≤ k^b) :
    (w ≤ 12*(b+1)*R N k ∧ R N k ≤ 2*w) ∧
    (k*w ≤ 12*(b+1)*globalCount N k ∧ globalCount N k ≤ 4*k*w) := by
  have hn : k < N := by omega
  have hnw : N-k=w := by omega
  have hr := right_tags e (by omega) hw0 hs
  have hl := left_tags e (by omega) hw0 hs
  have tr := many_tags (n:=N) (t:=w) (by omega) (by omega) hc (by omega)
    (hb.trans (Nat.pow_le_pow_left hn.le _))
  have tl := many_tags (n:=k) (t:=(w+1)/2) hk (by omega) hc (by omega)
    ((Nat.pow_le_pow_left (by omega) _).trans hb)
  have hu := global_upper hn
  have hr' := table_upper (N:=N) (k:=k)
  rw [hnw] at hu hr'
  refine ⟨⟨?_,hr'⟩,⟨?_,hu⟩⟩
  · nlinarith only [tr,Nat.mul_le_mul_left (b+1) hr]
  · nlinarith only [Nat.mul_le_mul_left k tl,Nat.mul_le_mul_left (b+1) hl]

variable {E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]

private theorem of_estimates {N k w b : ℕ}
    (est : (w ≤ 12*(b+1)*R N k ∧ R N k ≤ 2*w) ∧
      (k*w ≤ 12*(b+1)*globalCount N k ∧ globalCount N k ≤ 4*k*w)) :
    Compared N k ((48*(b+1):ℕ):E) := by
  obtain ⟨⟨a,c⟩,⟨d,e⟩⟩ := est
  have h : k*R N k ≤ 48*(b+1)*globalCount N k ∧ globalCount N k ≤ 48*(b+1)*k*R N k := by
    constructor
    · nlinarith only [Nat.mul_le_mul_left k c,d,Nat.zero_le (k*w)]
    · nlinarith only [e,Nat.mul_le_mul_left k a]
  unfold Compared
  exact_mod_cast h

theorem Compared.mono {N k : ℕ} {C C' : E} (h : Compared N k C) (hc : C ≤ C') :
    Compared N k C' := by
  exact ⟨h.1.trans (by gcongr),h.2.trans (by gcongr)⟩

theorem coarse {N k : ℕ} (hk : 0 < k) (hn : k < N) :
    Compared N k ((4*(N-k):ℕ):E) := by
  have hpr : 1 ≤ R N k := card_pos.mpr ⟨_,top_mem hn⟩
  have hy : k^2/N ≤ k-1 := by
    have he := (first_spec hk hn).2.1
    unfold first at he
    omega
  have hl := global_lower (t:=1) hk hy (by simp)
  have h : k*R N k ≤ 4*(N-k)*globalCount N k ∧ globalCount N k ≤ 4*(N-k)*k*R N k := by
    constructor
    · nlinarith only [Nat.mul_le_mul_left k (table_upper (N:=N) (k:=k)), Nat.mul_le_mul_left (N-k) hl]
    · nlinarith only [global_upper hn,Nat.mul_le_mul_left (4*(N-k)*k) hpr]
  unfold Compared
  exact_mod_cast h

/-- No density or sieve hypothesis. In the indicated region the constants
    for large k grow linearly in the reciprocal power saving. -/
theorem near_large {N k b : ℕ} (hn : k < N)
    (hk : (cutoff (2*b+1))^2 ≤ k) (hb : (N-k)^(b+1) ≤ k^b) :
    Compared N k ((96*(b+1):ℕ):E) := by
  by_cases he : (N-k)^2 < N
  · apply (edge_comparison hn he).mono
    exact_mod_cast (show 8 ≤ 96*(b+1) by omega)
  let w := N-k
  let r := 2*b+1
  have e : N=k+w := by dsimp [w]; omega
  have hw0 : 0 < w := by omega
  have hs : N ≤ w^2 := Nat.le_of_not_gt he
  have hc : cutoff r ≤ w := by
    apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    exact hk.trans (hn.le.trans hs)
  have hc' : 2^(r+1) ≤ cutoff r := by
    calc
      _ ≤ 2^(32*(r+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ cutoff r := by
        unfold cutoff
        exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  have hk' : cutoff r ≤ k := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hk
  have h2 : 2^(r+1) ≤ k := hc'.trans hk'
  have hk1 : 1 < k := (show 2 ≤ 2^(r+1) from Nat.le_self_pow (by omega) _).trans h2
  have hr : (2*w)^(r+1) ≤ k^r := by
    rw [mul_pow]
    calc
      _ ≤ k * (k^b)^2 := by
        apply Nat.mul_le_mul h2
        rw [show r+1 = (b+1)*2 by dsimp [r]; omega,pow_mul]
        exact Nat.pow_le_pow_left hb _
      _ = k^r := by rw [← pow_mul, ← pow_succ', Nat.mul_comm b]
  have hw : 2*w ≤ k := by
    apply (Nat.pow_le_pow_iff_left (n:=r+1) (by omega)).mp
    exact hr.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [show 96*(b+1) = 48*(r+1) by dsimp [r]; omega]
  exact of_estimates (near_estimates e hk1 hw0 hw hs hc hr)

/-- Uniformity down to k = 1. The exponent b is chosen once for the entire family. -/
theorem near_uniform (b : ℕ) :
    ∃ C : E, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N → (N-k)^(b+1) ≤ k^b → Compared N k C := by
  let B := cutoff (2*b+1)^2
  let c := 96*(b+1) + 4*B
  refine ⟨(c:E),by exact_mod_cast (show 0 < c by dsimp [c]; omega),?_⟩
  intro N k hk hn hb
  by_cases h : B ≤ k
  · apply (near_large hn h hb).mono
    exact_mod_cast (show 96*(b+1) ≤ c by dsimp [c]; omega)
  · have hw : N-k ≤ k := by
      apply (Nat.pow_le_pow_iff_left (n:=b+1) (by omega)).mp
      exact hb.trans (Nat.pow_le_pow_right hk (by omega))
    apply (coarse hk hn).mono
    exact_mod_cast (show 4*(N-k) ≤ c by dsimp [c]; omega)

end Window
