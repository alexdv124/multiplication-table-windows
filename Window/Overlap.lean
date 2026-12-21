import Window.Comparison

namespace Window
open Finset
open scoped Classical

private def bad (k d e : ℕ) := (Ioc 0 k).filter (fun j => e ∣ d*j)

/-- Every collision with a larger divisor gives a distinct small quotient. -/
private theorem collision {k d e : ℕ} (h : d < e) (he : k ≤ 2*e) :
    (bad k d e).card ≤ 2*(e-d) := by
  have hp : 0 < e := by omega
  have hd (j : ℕ) (hj : j ∈ bad k d e) : e ∣ (e-d)*j := by
    rw [Nat.mul_sub_right_distrib]
    exact Nat.dvd_sub (dvd_mul_right _ _) (mem_filter.mp hj).2
  have hi : (bad k d e).card ≤ (Ioc 0 (2*(e-d))).card := by
    refine card_le_card_of_injOn (fun j => (e-d)*j/e) ?_ ?_
    · intro j hj
      obtain ⟨hj0,hj1⟩ := mem_Ioc.mp (mem_filter.mp hj).1
      refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (by omega) hj0) (hd j hj)) hp, ?_⟩
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [Nat.div_mul_cancel (hd j hj)]
      nlinarith only [Nat.mul_le_mul_left (e-d) (hj1.trans he)]
    · intro i hi j hj eq
      apply Nat.eq_of_mul_eq_mul_left (show 0 < e-d by omega)
      exact (Nat.div_mul_cancel (hd i hi)).symm.trans
        ((congrArg (· * e) eq).trans (Nat.div_mul_cancel (hd j hj)))
  simpa using hi

private def good (k d : ℕ) := Ioc 0 k \ (Ioc d k).biUnion (bad k d)

private theorem good_card {k d : ℕ} (hd : k ≤ 2*d) (hs : 4*(k-d)^2 ≤ k) :
    k ≤ 2*(good k d).card := by
  let B := (Ioc d k).biUnion (bad k d)
  have sub : B ⊆ Ioc 0 k := by
    intro j hj
    obtain ⟨e,_,h⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp h).1
  have ub : B.card ≤ 2*(k-d)^2 := by
    calc
      _ ≤ ∑ e ∈ Ioc d k, (bad k d e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ Ioc d k, 2*(k-d) := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨h1,h2⟩ := mem_Ioc.mp he
        exact (collision h1 (by omega)).trans (by omega)
      _ = _ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_id]; ring
  have eq := card_sdiff_add_card_eq_card sub
  rw [Nat.card_Ioc] at eq
  change k ≤ 2*(Ioc 0 k \ B).card
  omega

private def products (k d : ℕ) := (good k d).image (d * ·)

private theorem separated {k d e : ℕ} (h : d < e) (he : e ≤ k) :
    Disjoint (products k d) (products k e) := by
  apply disjoint_left.mpr
  intro m hd hm
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  obtain ⟨i,_,eq⟩ := mem_image.mp hm
  have hin := mem_sdiff.mp hj
  exact hin.2 (mem_biUnion.mpr ⟨e,mem_Ioc.mpr ⟨h,he⟩,mem_filter.mpr ⟨hin.1,⟨i,eq.symm⟩⟩⟩)

/-- A top subband gives a lower bound on the global count without any sieve input. -/
theorem global_lower {N k t : ℕ} (ht : t ≤ k) (hy : k^2/N ≤ k-t)
    (hs : 4*(t-1)^2 ≤ k) :
    k*t ≤ 2*globalCount N k := by
  let S := Ioc (k-t) k
  have sub : S.biUnion (products k) ⊆ hits 0 (2*k^2) (k^2/N) k := by
    intro m hm
    obtain ⟨d,hd,hm⟩ := mem_biUnion.mp hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    obtain ⟨hj0,hj1⟩ := mem_Ioc.mp (mem_sdiff.mp hj).1
    exact mem_hits.mpr ⟨⟨Nat.mul_pos (by omega) hj0, by nlinarith [Nat.mul_le_mul h2 hj1]⟩,
      d,by omega,h2,dvd_mul_right _ _⟩
  have dis : (S : Set ℕ).PairwiseDisjoint (products k) := by
    intro d hd e he h
    rcases h.lt_or_gt with hh | hh
    · exact separated hh (mem_Ioc.mp he).2
    · exact (separated hh (mem_Ioc.mp hd).2).symm
  have lb := card_le_card sub
  rw [card_biUnion dis] at lb
  change _ ≤ 2*(hits 0 (2*k^2) (k^2/N) k).card
  apply le_trans _ (Nat.mul_le_mul_left 2 lb)
  rw [mul_sum]
  calc
    _ = ∑ _d ∈ S, k := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, show S.card = t by simp [S, Nat.sub_sub_self ht], mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
      have hkd : k-d ≤ t-1 := by omega
      have hsq : 4*(k-d)^2 ≤ k := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hkd 2)).trans hs
      unfold products
      rw [card_image_of_injective _ (fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) eq)]
      apply good_card _ hsq
      nlinarith [Nat.sub_add_cancel hu, Nat.le_self_pow (by decide : 2 ≠ 0) (k-d)]


theorem global_upper {N k : ℕ} (hn : k < N) :
    globalCount N k ≤ 4*k*(N-k) := by
  have hp : 0 < N := by omega
  have hw : k-(N-k) ≤ k^2/N := by
    rw [Nat.le_div_iff_mul_le hp]
    by_cases h : k ≤ N-k
    · rw [Nat.sub_eq_zero_of_le h,zero_mul]; omega
    · have e : k-(N-k)+N=2*k := by omega
      nlinarith [congrArg (· * N) e, Nat.sub_add_cancel hn.le, sq_nonneg (N-k : ℤ)]
  let S := Ioc (k^2/N) k
  let M := fun d : ℕ => (Ioc 0 (0+2*k^2)).filter (d ∣ ·)
  have sub : hits 0 (2*k^2) (k^2/N) k ⊆ S.biUnion M := by
    intro m hm
    obtain ⟨h,d,h1,h2,hd⟩ := mem_hits.mp hm
    exact mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨h1,h2⟩,mem_filter.mpr ⟨mem_Ioc.mpr h,hd⟩⟩
  by_cases hn2 : N ≤ 2*k
  · calc
      _ ≤ ∑ d ∈ S, (M d).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _d ∈ S, 4*k := by
        refine sum_le_sum fun d hd => ?_
        have hl := (mem_Ioc.mp hd).1
        have hdp : 0 < d := by omega
        have e := (Nat.div_lt_iff_lt_mul hp).mp hl
        have hq : 2*k^2/d < 2*N := (Nat.div_lt_iff_lt_mul hdp).mpr (by nlinarith)
        dsimp [M]
        rw [card_mul _ _ _ hdp, zero_add, Nat.zero_div,Nat.sub_zero]
        omega
      _ ≤ 4*k*(N-k) := by
        dsimp [S]
        rw [sum_const, nsmul_eq_mul,Nat.cast_id,Nat.card_Ioc,mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
  · have hu : globalCount N k ≤ 2*k^2 := by
      unfold globalCount H hits
      exact card_filter_le _ _ |>.trans (by simp)
    exact hu.trans (by nlinarith [Nat.mul_le_mul_left k (by omega : k ≤ N-k)])

/-- An unconditional two-sided theorem, including the last window. -/
theorem edge_comparison {E : Type*} [CommRing E] [LinearOrder E] [IsStrictOrderedRing E]
    {N k : ℕ} (hn : k < N) (hs : (N-k)^2 < N) : Compared N k (8:E) := by
  let w := N-k
  let t := (w+1)/2
  have e : N=k+w := by dsimp [w]; omega
  have hw : w^2 < k+w := by rw [← e]; exact hs
  have hw' : w ≤ k := by
    by_contra! bad
    by_cases h : w ≤ 1
    · have heq : w=1 := by omega
      rw [heq] at hw; norm_num at hw; omega
    · nlinarith
  have hw0 : 0 < w := by omega
  have ht : t ≤ w := by dsimp [t]; omega
  have ht2 : w ≤ 2*t := by dsimp [t]; omega
  have hy : k^2/N ≤ k-t := by
    have hq : k^2/N < k-w+1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < N),e]
      nlinarith only [hw,congrArg (fun u => u*(k+w)) (Nat.sub_add_cancel hw')]
    omega
  have hsq : 4*(t-1)^2 ≤ k := by
    have e2 : 2*(t-1) ≤ w-1 := by dsimp [t]; omega
    nlinarith [Nat.pow_le_pow_left e2 2, Nat.sub_add_cancel hw0]
  have lo := global_lower (ht.trans hw') hy hsq
  have hi := global_upper hn
  have he : R N k = 2*w := table_edge hn hs
  have h : k*R N k ≤ 8*globalCount N k ∧ globalCount N k ≤ 8*k*R N k := by
    change globalCount N k ≤ 4*k*w at hi
    rw [he]
    constructor
    · nlinarith only [lo,Nat.mul_le_mul_left k ht2]
    · nlinarith
  unfold Compared
  exact_mod_cast h

end Window
