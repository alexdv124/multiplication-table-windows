import Window.Middle.Discrepancy

import Window.Transfer

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical

def support (lo k : ℕ) (S : Finset ℕ) := S.biUnion fun s => Ioc (lo/s) (k/s)

theorem in_support {lo k a i : ℕ} :
    i ∈ support lo k a.divisors ↔ ∃ s ∈ a.divisors, lo < s*i ∧ s*i ≤ k := by
  unfold support
  rw [mem_biUnion]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have hp := Nat.pos_of_mem_divisors hs
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,mul_comm i]

theorem weight_indicator (lo k a i : ℕ) :
    (oneHit ℝ).val (counts (band lo k) a i) =
      if i ∈ support lo k a.divisors then 1 else 0 := by
  have he : counts (band lo k) a i () ≠ 0 ↔ i ∈ support lo k a.divisors := by
    rw [counts,← Nat.pos_iff_ne_zero,card_pos,in_support]
    exact ⟨fun ⟨s,hs⟩ => ⟨s,(mem_filter.mp hs).1,(mem_filter.mp hs).2⟩,
      fun ⟨s,hs,he⟩ => ⟨s,mem_filter.mpr ⟨hs,he⟩⟩⟩
  simp only [oneHit,← he,ne_eq,ite_not]

theorem subset_support {lo k a : ℕ} : support lo k a.divisors ⊆ Ioc 0 k := by
  intro i hi
  obtain ⟨s,hs,h1,h2⟩ := in_support.mp hi
  have hp := Nat.pos_of_mem_divisors hs
  refine mem_Ioc.mpr ⟨?_,(Nat.le_mul_of_pos_left i hp).trans h2⟩
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at h1

private theorem peel {lo k s : ℕ} {S : Finset ℕ} (hs : 0 < s) (h : ∀ t ∈ S, s < t) :
    ∃ u : ℕ, lo/s ≤ u ∧
      support lo k (insert s S) = Ioc u (k/s) ∪ support lo k S ∧
      Disjoint (Ioc u (k/s)) (support lo k S) := by
  let B := support lo k S
  have he : support lo k (insert s S) = Ioc (lo/s) (k/s) ∪ B := biUnion_insert
  rcases B.eq_empty_or_nonempty with hB|hB
  · refine ⟨lo/s,le_rfl,he,?_⟩
    change Disjoint _ B
    simp [hB]
  let u := max (lo/s) (B.max' hB)
  have cap : ∀ i ∈ B, i ≤ u := fun i hi =>
    (B.le_max' i hi).trans (le_max_right _ _)
  refine ⟨u,le_max_left _ _,?_,disjoint_left.mpr (fun i hi hb =>
    (not_le.mpr (mem_Ioc.mp hi).1) (cap i hb))⟩
  rw [he]
  ext i
  rw [mem_union,mem_union,mem_Ioc,mem_Ioc]
  constructor
  · rintro (⟨h1,h2⟩|hi)
    · by_cases hui : u < i
      · exact .inl ⟨hui,h2⟩
      right
      obtain ⟨t,ht,hm⟩ := mem_biUnion.mp (B.max'_mem hB)
      obtain ⟨_,hhi⟩ := mem_Ioc.mp hm
      have hlow : lo/t ≤ lo/s := Nat.div_le_div_left (h t ht).le hs
      refine mem_biUnion.mpr ⟨t,ht,mem_Ioc.mpr ⟨hlow.trans_lt h1,?_⟩⟩
      dsimp [u] at hui
      omega
    · exact .inr hi
  · exact Or.imp (fun hh => ⟨(le_max_left _ _).trans_lt hh.1,hh.2⟩) id

/-- Apply an interval estimate to a union of overlapping bands with no
    overcount. At most one new interval is needed for each divisor. -/
theorem sum_support {lo k a : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ s ∈ a.divisors, ∀ u ≥ lo/s, |∑ i ∈ Ioc u (k/s), f i| ≤ c) :
    |∑ i ∈ support lo k a.divisors, f i| ≤ a.divisors.card * c := by
  generalize he : a.divisors = S
  have hsub : S ⊆ a.divisors := he ▸ Subset.rfl
  clear he
  induction S using induction_on_min with
  | empty => simp [support]
  | insert s S hmin ih =>
    have hs := hsub (mem_insert_self s S)
    have hn : s ∉ S := fun h => (hmin s h).false
    obtain ⟨u,hlo,eq,hd⟩ := peel (lo:=lo) (k:=k) (Nat.pos_of_mem_divisors hs) hmin
    rw [eq,sum_union hd,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add (h s hs u hlo)
      (ih ((subset_insert _ _).trans hsub))).trans (by linarith))

theorem sum_multiple (f : ℕ → ℝ) (x y d : ℕ) (hd : 0 < d) :
    (∑ i ∈ Ioc x y, if d ∣ i then f i else 0) =
    ∑ j ∈ Ioc (x/d) (y/d), f (j*d) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => j*d)
  · intro j hj
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp h1,
      (Nat.le_div_iff_mul_le hd).mp h2⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hd he
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h1
    exact ⟨i/d,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.div_mul_cancel h2]),
      Nat.div_le_div_right hu⟩,Nat.div_mul_cancel h2⟩
  · intros; rfl

end
end Window.Middle
