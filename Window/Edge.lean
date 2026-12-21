import Window.Basic

namespace Window
open Finset

/-- For a fixed larger factor b > k, at most two of its multiples fit. -/
theorem table_upper {N k : ℕ} : R N k ≤ 2*(N-k) := by
  let v (j b : ℕ) := (k^2 / b + j) * b
  have hsub : table N k ⊆ (Ioc k N).image (v 1) ∪ (Ioc k N).image (v 2) := by
    intro m hm
    obtain ⟨⟨hlo,hhi⟩,ht⟩ := mem_table.mp hm
    obtain ⟨a,b,_,hab,hb,rfl⟩ := inTable_sort ht
    have hk : k < b := by
      by_contra! bad
      nlinarith [Nat.mul_le_mul (hab.trans bad) bad]
    have hp : 0 < b := by omega
    have ha : k^2/b < a := (Nat.div_lt_iff_lt_mul hp).mpr hlo
    have hu : a ≤ k^2/b + 2 := by
      by_contra! bad
      have hg := Nat.mul_le_mul_right b (show k^2/b + 3 ≤ a from bad)
      have hl : k+1 ≤ b := hk
      nlinarith only [hg, hl, hhi, Nat.lt_mul_div_succ (k^2) hp]
    have hi := mem_Ioc.mpr (And.intro hk hb)
    rw [mem_union]
    rcases (show a = k^2/b+1 ∨ a = k^2/b+2 by omega) with h|h
    · left
      exact mem_image.mpr ⟨b,hi, by simp [v,h]⟩
    · right
      exact mem_image.mpr ⟨b,hi, by simp [v,h]⟩
  have hb := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [Nat.card_Ioc] at hb
  unfold R
  omega

private def row (k r j : ℕ) := (k+j)*(k+r-j)

private theorem row_add {k r j : ℕ} (hj : j ≤ k+r) :
    row k r j + j*j = k^2 + k*r + r*j := by
  unfold row
  have e := Nat.sub_add_cancel hj
  nlinarith only [congrArg (fun t => (k+j)*t) e]

private theorem row_inj (k w r : ℕ) (hw : w ≤ k) (hr : r ≤ 2) :
    Set.InjOn (row k r) ↑(Ioc 0 w) := by
  have hs : ∀ i ∈ Ioc 0 w, ∀ j ∈ Ioc 0 w, i < j → row k r j < row k r i := by
    intro i hi j hj h
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    have hl : (i+j)*i + r*j < (i+j)*j + r*i := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from h)
      have hp : r+1 ≤ i+j := by omega
      nlinarith only [Nat.mul_le_mul_right (d+1) hp, congrArg (fun t => t*(i+j)) hd,
        congrArg (fun t => r*t) hd, hd, Nat.zero_le d]
    nlinarith only [hl,row_add (r:=r) (j:=i) (k:=k) (by omega),
      row_add (r:=r) (j:=j) (k:=k) (by omega)]
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hs i hi j hj h).ne he.symm)
  · exact h
  · exact False.elim ((hs j hj i hi h).ne he)

private theorem row_band {k w j r : ℕ} (hw : w ≤ k) (hn : w^2 < k+w)
    (hj : j ∈ Ioc 0 w) (hr : r=1 ∨ r=2) :
    row k r j ∈ table (k+w) k ∧
      (r=1 → row k r j ≤ k^2+k) ∧ (r=2 → k^2+k < row k r j) := by
  obtain ⟨hp,hj'⟩ := mem_Ioc.mp hj
  have bound : j*j + w ≤ w*w + j := by
    have hmul := Nat.mul_le_mul_right (j+w-1) hj'
    have hadd : j+w-1+1=j+w := by omega
    nlinarith only [hmul,congrArg (fun t => t*j) hadd,congrArg (fun t => t*w) hadd]
  have he := row_add (k:=k) (r:=r) (j:=j) (by omega)
  have hlo : k^2 < row k r j := by
    rcases hr with rfl|rfl <;> nlinarith
  have hhi : row k r j ≤ (k+1)^2 := by
    rcases hr with rfl|rfl <;> nlinarith [Nat.mul_le_mul_left j hp]
  refine ⟨mem_table.mpr ⟨⟨hlo,hhi⟩, k+j,k+r-j,by omega,by omega,by omega,by omega,rfl⟩,
    ?_,?_⟩
  · rintro rfl
    nlinarith
  · rintro rfl
    nlinarith

/-- Exact count, including the upper square, up to the first overlap. -/
theorem table_edge {N k : ℕ} (hn : k < N) (h : (N-k)^2 < N) :
    R N k = 2*(N-k) := by
  let w := N-k
  have e : N = k+w := by dsimp [w]; omega
  have hw2 : w^2 < k+w := by rw [← e]; exact h
  have hw : w ≤ k := by
    by_contra! hh
    have hw' : 2 ≤ w ∨ k=0 := by omega
    rcases hw' with hh'|hh' <;> nlinarith
  let A := (Ioc 0 w).image (row k 1)
  let B := (Ioc 0 w).image (row k 2)
  have ha : ∀ m ∈ A, m ∈ table N k ∧ m ≤ k^2+k := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have ht := row_band (r:=1) hw hw2 hj (.inl rfl)
    exact ⟨e.symm ▸ ht.1,ht.2.1 rfl⟩
  have hb : ∀ m ∈ B, m ∈ table N k ∧ k^2+k < m := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have ht := row_band (r:=2) hw hw2 hj (.inr rfl)
    exact ⟨e.symm ▸ ht.1,ht.2.2 rfl⟩
  have dis : Disjoint A B :=
    disjoint_left.mpr (fun m h1 h2 => (not_lt_of_ge (ha m h1).2) (hb m h2).2)
  have sub : A ∪ B ⊆ table N k := union_subset (fun m hm => (ha m hm).1)
    (fun m hm => (hb m hm).1)
  have lb := card_le_card sub
  rw [card_union_of_disjoint dis] at lb
  dsimp [A,B] at lb
  rw [card_image_of_injOn (row_inj k w 1 hw (by decide)),
    card_image_of_injOn (row_inj k w 2 hw (by decide)), Nat.card_Ioc] at lb
  exact le_antisymm table_upper (by unfold R; change 2*w ≤ _; omega)

end Window
