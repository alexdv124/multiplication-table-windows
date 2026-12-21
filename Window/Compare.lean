import Window.Basic

namespace Window
open Finset
open scoped Classical

/-- The least permitted divisor in the open band. -/
def first (N k : ℕ) := k^2/N + 1

theorem first_spec {N k : ℕ} (hk : 0 < k) (hn : k < N) :
    0 < first N k ∧ first N k ≤ k ∧ k^2 < N * first N k := by
  have hp : 0 < N := by omega
  refine ⟨Nat.succ_pos _, ?_, Nat.lt_mul_div_succ (k^2) hp⟩
  change k^2/N < k
  rw [Nat.div_lt_iff_lt_mul hp, sq]
  exact Nat.mul_lt_mul_of_pos_left hn hk

private theorem gap {k N d : ℕ} (h : k^2 < N*d) (hd : d ≤ N) :
    k^2 + 2*k < (N+1)*(d+1) := by
  have q : 4*(N*d) ≤ (N+d)^2 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd
    nlinarith
  by_contra! bad
  have hn : N+d ≤ 2*k := by nlinarith
  nlinarith [Nat.mul_self_le_mul_self hn]

theorem safe_divisor {N k d m : ℕ} (hk : 0 < k) (hn : k < N)
    (hd : first N k < d) (hd' : d ≤ k) (hm : m ∈ Ioc (k^2) (k^2 + 2*k))
    (hdiv : d ∣ m) : inTable N m := by
  obtain ⟨_,hf,hprod⟩ := first_spec hk hn
  have hgt := gap hprod (hf.trans hn.le)
  obtain ⟨q, rfl⟩ := hdiv
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  refine ⟨d,q,by omega,by omega,?_,?_,rfl⟩
  · by_contra! hz
    have : q = 0 := by omega
    simp [this] at h1
  · by_contra! hq
    have hmul := Nat.mul_le_mul (show N+1 ≤ q from hq)
      (show first N k + 1 ≤ d from hd)
    nlinarith only [hmul, hgt, h2]

theorem table_subset {N k : ℕ} (hn : k < N) :
    table N k ⊆ insert ((k+1)^2) (hits (k^2) (2*k) (k^2/N) k) := by
  intro m hm
  obtain ⟨⟨hlo,hhi⟩,ht⟩ := mem_table.mp hm
  rw [mem_insert]
  by_cases he : m = (k+1)^2
  · exact Or.inl he
  right
  obtain ⟨a,b,_,hab,hb,rfl⟩ := inTable_sort ht
  have hstrict : a*b + 1 ≤ (k+1)^2 := by omega
  refine mem_hits.mpr ⟨⟨hlo,by nlinarith⟩, a, ?_, ?_, dvd_mul_right a b⟩
  · exact (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr
      (hlo.trans_le (Nat.mul_le_mul_left _ hb))
  · by_contra! ha
    have h := Nat.mul_le_mul (show k+1 ≤ a from ha) (show k+1 ≤ b by omega)
    nlinarith

/-- Every false positive is a multiple of a single predetermined integer. -/
theorem excess_subset {N k : ℕ} (hk : 0 < k) (hn : k < N) :
    hits (k^2) (2*k) (k^2/N) k ⊆
      (table N k).erase ((k+1)^2) ∪
      (Ioc (k^2) (k^2 + 2*k)).filter (first N k ∣ ·) := by
  intro m hm
  obtain ⟨⟨hlo,hhi⟩, d, hd, hd', hdiv⟩ := mem_hits.mp hm
  have hi := mem_Ioc.mpr (And.intro hlo hhi)
  have hl : first N k ≤ d := hd
  rcases hl.eq_or_lt with eq | hlt
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, eq.symm ▸ hdiv⟩))
  · exact mem_union.mpr (.inl (mem_erase.mpr ⟨by nlinarith, mem_table.mpr
      ⟨⟨hlo, by nlinarith⟩, safe_divisor hk hn hlt hd' hi hdiv⟩⟩))

theorem boundary {N k : ℕ} (hk : 0 < k) (hn : k < N) :
    R N k ≤ D N k + 1 ∧ D N k + 1 ≤ R N k + (2*k) / first N k + 1 := by
  have htop := top_mem hn
  have hpr := card_pos.mpr (show (table N k).Nonempty from ⟨_,htop⟩)
  have he := (card_le_card (excess_subset hk hn)).trans (card_union_le _ _)
  rw [card_erase_of_mem htop] at he
  have hc := (card_mul_bounds (k^2) (2*k) _ (first_spec hk hn).1).2
  have ha := (card_le_card (table_subset hn)).trans (card_insert_le _ _)
  unfold R D
  exact ⟨ha, by omega⟩

theorem count_second {N k : ℕ} (hk : 0 < k) (hn : k < N)
    (hf : first N k < k) :
    2*k / (first N k + 1) + 1 ≤ R N k := by
  let d := first N k + 1
  have hsub : (Ioc (k^2) (k^2+2*k)).filter (d ∣ ·) ⊆ (table N k).erase ((k+1)^2) := by
    intro m hm
    obtain ⟨hpos, hdiv⟩ := mem_filter.mp hm
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hpos
    exact mem_erase.mpr ⟨by nlinarith, mem_table.mpr ⟨⟨hlo,by nlinarith⟩,
      safe_divisor hk hn (Nat.lt_succ_self _) hf hpos hdiv⟩⟩
  have h := (card_mul_bounds (k^2) (2*k) d (Nat.succ_pos _)).1.trans (card_le_card hsub)
  rw [card_erase_of_mem (top_mem hn)] at h
  have hpr := card_pos.mpr (show (table N k).Nonempty from ⟨_,top_mem hn⟩)
  unfold R
  dsimp [d] at h
  omega

/-- The constants do not depend on the distance from the table edge. -/
theorem table_band_comparable {N k : ℕ} (hk : 0 < k) (hn : k < N) :
    D N k ≤ 3 * R N k ∧ R N k ≤ 2 * D N k := by
  obtain ⟨hp,hf,_⟩ := first_spec hk hn
  obtain ⟨hu, he⟩ := boundary hk hn
  have hpr : 0 < R N k := card_pos.mpr ⟨_,top_mem hn⟩
  have hpd : 0 < D N k := by
    apply card_pos.mpr
    refine ⟨k^2 + k, mem_hits.mpr ⟨⟨by omega, by omega⟩, k, hf, le_rfl, ?_⟩⟩
    rw [sq]
    exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
  refine ⟨?_, by omega⟩
  rcases hf.eq_or_lt with h | h
  · rw [h, Nat.mul_div_cancel _ hk] at he
    omega
  · have hh := count_second hk hn h
    have hq : 2*k / first N k < 2 * R N k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      have hmul := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (first N k))).mp
        (show 2*k / (first N k + 1) < R N k from hh)
      have hmono := Nat.mul_le_mul_left (R N k) (show first N k + 1 ≤ 2*first N k by omega)
      nlinarith only [hmul,hmono]
    omega

end Window
