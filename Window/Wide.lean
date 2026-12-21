import Window.Blocks

namespace Window
open Finset
open scoped Classical

/-- A lower bound for any translate contained in (0, 2k²], in units of k. -/
theorem translated_lower {k r x h lo q : ℕ}
    (hs : r^2 ≤ k) (hu : k ≤ 2*r^2) (hr : 32 ≤ r) (hc : cutoff 2 ≤ r)
    (hl : lo ≤ 2*r) (hx : x+h ≤ 2*k^2) (hq : q*k ≤ h) :
    q*k ≤ 216*(hits x h lo k).card := by
  let M := hits x h lo k
  let P := bigPrimes k r
  have ps (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ 2*r < p := by
    obtain ⟨hp',hl'⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp').2,hl'⟩
  have ms (m : ℕ) (hm : m ∈ M) : 0 < m ∧ m < (2*r)^4 := by
    obtain ⟨h1,h2⟩ := (mem_hits.mp hm).1
    refine ⟨by omega, (h2.trans hx).trans_lt ?_⟩
    nlinarith only [Nat.pow_le_pow_left hu 2, Nat.pow_pos (show 0 < r by omega) (n:=4)]
  have lower (p : ℕ) (hp : p ∈ P) : q*(k/p) ≤ (M.filter (p ∣ ·)).card := by
    have hp' := (ps p hp).1.pos
    have hd : q*(k/p) ≤ h/p := by
      rw [Nat.le_div_iff_mul_le hp',mul_assoc]
      exact (Nat.mul_le_mul_left q (Nat.div_mul_le_self _ _)).trans hq
    apply hd.trans
    apply (card_mul_bounds x h p hp').1.trans
    apply card_le_card
    intro m hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_hits.mpr ⟨mem_Ioc.mp h1,p,hl.trans_lt (ps p hp).2,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1,h2⟩,h2⟩
  have he := (sum_le_sum lower).trans (incidence_sum (by omega) ps ms)
  rw [← mul_sum] at he
  change _ ≤ 216*M.card
  have sup : k ≤ 72*∑ p ∈ P, k/p := prime_supply hs hu hr hc
  nlinarith only [Nat.mul_le_mul_left q sup,he]

private theorem low_band {N k : ℕ} (hn : k < N) (hb : k^3 ≤ N^2) :
    k^2/N ≤ k.sqrt := by
  have hp : 0 < N := by omega
  rw [Nat.le_sqrt]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n:=2))
  calc
    _ = (k^2/N*N)^2 := by ring
    _ ≤ (k^2)^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 2
    _ = k*k^3 := by ring
    _ ≤ k*N^2 := Nat.mul_le_mul_left k hb

theorem wide_estimates {N k : ℕ} (hn : k < N) (hb : k^3 ≤ N^2)
    (hk : cutoff 2 ≤ k.sqrt) :
    (k ≤ 324*R N k ∧ R N k ≤ 4*k) ∧
    (k^2 ≤ 108*globalCount N k ∧ globalCount N k ≤ 2*k^2) := by
  have hr : 32 ≤ k.sqrt := le_trans (show 32 ≤ cutoff 2 by unfold cutoff; norm_num) hk
  have hp : 2 ≤ k := by have := Nat.sqrt_le_self k; omega
  have hs : k.sqrt^2 ≤ k := by rw [sq]; exact Nat.sqrt_le _
  have hu : k ≤ 2*k.sqrt^2 := by nlinarith [Nat.lt_succ_sqrt k]
  have hl : k^2/N ≤ 2*k.sqrt := (low_band hn hb).trans (by omega)
  have lo : 2*k ≤ 216*D N k :=
    translated_lower hs hu hr hk hl (by nlinarith) le_rfl
  have hi : 2*k*k ≤ 216*globalCount N k :=
    translated_lower hs hu hr hk hl (by simp) (by nlinarith)
  have comp := table_band_comparable (by omega) hn
  have du : D N k ≤ 2*k := by
    unfold D hits
    exact (card_filter_le _ _).trans (by simp)
  have gu : globalCount N k ≤ 2*k^2 := by
    unfold globalCount H hits
    exact (card_filter_le _ _).trans (by simp)
  exact ⟨⟨by omega,by omega⟩,by nlinarith only [hi],gu⟩

variable {E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]

theorem wide_large {N k : ℕ} (hn : k < N) (hb : k^3 ≤ N^2) (hk : cutoff 2 ≤ k.sqrt) :
    Compared N k (648:E) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := wide_estimates hn hb hk
  have h : k*R N k ≤ 648*globalCount N k ∧ globalCount N k ≤ 648*k*R N k := by
    constructor
    · nlinarith only [Nat.mul_le_mul_left k h2,h3,Nat.zero_le (globalCount N k)]
    · nlinarith only [Nat.mul_le_mul_left k h1,h4]
  unfold Compared
  exact_mod_cast h

end Window
