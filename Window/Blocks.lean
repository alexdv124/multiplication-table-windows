import Window.Near

namespace Window
open Finset
open scoped Classical

def bigPrimes (k r : ℕ) := k.primesLE.filter (fun p => 2*r < p)
private def right (r i : ℕ) := (r-i)*r
private def block (r i : ℕ) := tags (right r i) r r

private theorem endpoints {k r i : ℕ} (hs : r^2 ≤ k) (hr : 32 ≤ r)
    (hi : i ∈ range (r/2)) :
    2*r ≤ right r i ∧ right r i ≤ k ∧ (2*r)^3 ≤ (right r i)^2 := by
  have hl : r^2 ≤ 2*right r i := by
    rw [mem_range] at hi
    unfold right
    nlinarith only [Nat.mul_le_mul_right r (show r ≤ 2*(r-i) by omega)]
  refine ⟨by nlinarith,?_,?_⟩
  · unfold right
    nlinarith only [Nat.mul_le_mul_right r (Nat.sub_le r i),hs]
  · nlinarith only [Nat.pow_le_pow_left hl 2, Nat.mul_le_mul_right (r^3) hr]

private theorem block_sub {k r i : ℕ} (hs : r^2 ≤ k) (hr : 32 ≤ r)
    (hi : i ∈ range (r/2)) : block r i ⊆ bigPrimes k r := by
  obtain ⟨h1,h2,_⟩ := endpoints hs hr hi
  intro p hp
  obtain ⟨hpr,hp,d,hd,hdiv⟩ := tag_spec (n:=right r i) (t:=r) (by omega) hp
  obtain ⟨hd0,hd1⟩ := mem_Ioc.mp hd
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (by omega) hdiv).trans (hd1.trans h2),hpr⟩, hp⟩

/-- Different blocks witnessing the same prime use different multiples. -/
private theorem block_repeat {k r p : ℕ} (hs : r^2 ≤ k) (hr : 32 ≤ r) :
    ((range (r/2)).filter (fun i => p ∈ block r i)).card ≤ k/p := by
  let B := (range (r/2)).filter (fun i => p ∈ block r i)
  have key (i : ℕ) (h : i ∈ B) :
      (r-i-1)*r < (right r i/p)*p ∧ right r i ≤ k := by
    obtain ⟨hi,hh⟩ := mem_filter.mp h
    obtain ⟨h1,h2,_⟩ := endpoints hs hr hi
    obtain ⟨_,_,d,hd,hdiv⟩ := tag_spec (n:=right r i) (t:=r) (by omega) hh
    obtain ⟨hd0,hd1⟩ := mem_Ioc.mp hd
    have hd' := Nat.mul_le_mul_right p (Nat.div_le_div_right (c:=p) hd1)
    rw [Nat.div_mul_cancel hdiv] at hd'
    rw [Nat.mul_sub_right_distrib,one_mul]
    exact ⟨hd0.trans_le hd',h2⟩
  have anti : ∀ i ∈ B, ∀ j ∈ B, i < j → right r j/p < right r i/p := by
    intro i hi j _ hij
    apply Nat.lt_of_mul_lt_mul_right
    apply lt_of_le_of_lt (Nat.div_mul_le_self _ _) _
    exact (Nat.mul_le_mul_right r (show r-j ≤ r-i-1 by omega)).trans_lt (key i hi).1
  apply le_trans _ (show (Ioc 0 (k/p)).card ≤ k/p by simp)
  refine card_le_card_of_injOn (fun i => right r i/p) ?_ ?_
  · intro i hi
    obtain ⟨h1,h2⟩ := key i hi
    refine mem_Ioc.mpr ⟨?_,Nat.div_le_div_right h2⟩
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at h1
    omega
  · intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact ((anti i hi j hj h).ne eq.symm).elim
    · exact h
    · exact ((anti j hj i hi h).ne eq).elim

theorem prime_supply {k r : ℕ} (hs : r^2 ≤ k) (hu : k ≤ 2*r^2)
    (hr : 32 ≤ r) (hc : cutoff 2 ≤ r) :
    k ≤ 72 * ∑ p ∈ bigPrimes k r, k/p := by
  let P := bigPrimes k r
  let B := range (r/2)
  have h1 : (r/2)*r ≤ 12 * ∑ i ∈ B, (block r i).card := by
    rw [mul_sum, ← show (∑ _i ∈ B, r) = (r/2)*r by simp [B]]
    apply sum_le_sum
    intro i hi
    obtain ⟨h1,_,h2⟩ := endpoints hs hr hi
    exact many_tags (b:=2) (n:=right r i) (by omega) h1 hc (by omega) h2
  have h2 : ∑ i ∈ B, (block r i).card ≤ ∑ p ∈ P, k/p := by
    calc
      _ = ∑ i ∈ B, ∑ p ∈ P, if p ∈ block r i then 1 else 0 := by
        refine sum_congr rfl fun i hi => ?_
        have he : P.filter (· ∈ block r i) = block r i := by
          ext p
          exact mem_filter.trans (and_iff_right_of_imp (fun hp => block_sub hs hr hi hp))
        rw [sum_boole,he,Nat.cast_id]
      _ = ∑ p ∈ P, ∑ i ∈ B, if p ∈ block r i then 1 else 0 := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun p _ => ?_
        rw [sum_boole,Nat.cast_id]
        exact block_repeat hs hr
  have h3 := Nat.mul_le_mul_right r (show r ≤ 3*(r/2) by omega)
  change k ≤ 72 * ∑ p ∈ P, k/p
  nlinarith only [h1,h2,h3,hu]

end Window
