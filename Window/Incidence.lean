import Window.Primes

namespace Window
open Finset
open scoped Classical

private theorem in_block {p n t : ℕ} (hp : p.Prime) (ht : t ≤ n)
    (hd : p ∣ n.descFactorial t) : ∃ d ∈ Ioc (n-t) n, p ∣ d := by
  induction t with
  | zero => simp [hp.ne_one] at hd
  | succ t ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact ⟨n-t,mem_Ioc.mpr (by omega),h⟩
    · obtain ⟨d,hh,hp'⟩ := ih (by omega) h
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hh
      exact ⟨d,mem_Ioc.mpr (by omega),hp'⟩

theorem tag_spec {p n t w : ℕ} (ht : t ≤ n) (h : p ∈ tags n t w) :
    Nat.Prime p ∧ 2*w < p ∧ ∃ d ∈ Ioc (n-t) n, p ∣ d := by
  obtain ⟨hd,hw⟩ := mem_filter.mp h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hd
  refine ⟨hp,hw,in_block hp ht ?_⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_of_dvd_right hd _

/-- Count incidences directly. A product smaller than the fourth power of the
    cutoff cannot carry four distinct prime labels. -/
theorem incidence_sum {w : ℕ} {P M : Finset ℕ} (hw : 0 < w)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*w < p)
    (hm : ∀ m ∈ M, 0 < m ∧ m < (2*w)^4) :
    ∑ p ∈ P, (M.filter (p ∣ ·)).card ≤ 3*M.card := by
  have upper (m : ℕ) (h : m ∈ M) : (P.filter (· ∣ m)).card ≤ 3 := by
    let S := P.filter (· ∣ m)
    have sub : S ⊆ m.primeFactors := by
      intro p hh
      obtain ⟨h1,h2⟩ := mem_filter.mp hh
      exact Nat.mem_primeFactors.mpr ⟨(hp p h1).1,h2,(hm m h).1.ne'⟩
    have ub : (2*w)^S.card ≤ m := by
      calc
        _ = ∏ _p ∈ S, 2*w := (prod_const _).symm
        _ ≤ ∏ p ∈ S, p := prod_le_prod fun p h1 => (hp p (mem_filter.mp h1).1).2.le
        _ ≤ m := Nat.le_of_dvd (hm m h).1
          (dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd _))
    by_contra! bad
    exact (not_le.mpr (hm m h).2) ((Nat.pow_le_pow_right (by omega) bad).trans ub)
  calc
    _ = ∑ p ∈ P, ∑ m ∈ M, if p ∣ m then 1 else 0 := by simp only [sum_boole,Nat.cast_id]
    _ = ∑ m ∈ M, ∑ p ∈ P, if p ∣ m then 1 else 0 := sum_comm
    _ ≤ ∑ _m ∈ M, 3 := by
      apply sum_le_sum
      intro m h
      simpa only [sum_boole,Nat.cast_id] using upper m h
    _ = _ := by simp [mul_comm]

theorem incidence {w r : ℕ} {P M : Finset ℕ} (hw : 0 < w)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*w < p)
    (hm : ∀ m ∈ M, 0 < m ∧ m < (2*w)^4)
    (hr : ∀ p ∈ P, r ≤ (M.filter (p ∣ ·)).card) :
    P.card*r ≤ 3*M.card := by
  rw [← show (∑ _p ∈ P, r) = P.card*r by simp]
  exact (sum_le_sum hr).trans (incidence_sum hw hp hm)

theorem right_tags {N k w : ℕ} (e : N = k+w) (hw : w ≤ k) (hw0 : 0 < w)
    (hs : N ≤ w^2) : (tags N w w).card ≤ 3*R N k := by
  have hn : w ≤ N := by omega
  rw [← Nat.mul_one (tags N w w).card]
  apply incidence hw0 (fun p h => ⟨(tag_spec hn h).1,(tag_spec hn h).2.1⟩)
  · intro m hm
    obtain ⟨h1,h2⟩ := (mem_table.mp hm).1
    refine ⟨by omega,h2.trans_lt ?_⟩
    rw [show (2*w)^4 = ((2*w)^2)^2 by ring]
    exact (Nat.pow_lt_pow_left (by nlinarith) (by decide))
  · intro p h
    obtain ⟨_,_,d,hd,hpd⟩ := tag_spec hn h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    have hd0 : 0 < d := by omega
    have hj : k^2/d < k := (Nat.div_lt_iff_lt_mul hd0).mpr
      (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    have hl := Nat.lt_mul_div_succ (k^2) hd0
    have hu : d*(k^2/d+1) ≤ (k+1)^2 := by nlinarith [Nat.mul_div_le (k^2) d]
    apply card_pos.mpr
    exact ⟨_,mem_filter.mpr ⟨mem_table.mpr ⟨⟨hl,hu⟩,
      d,k^2/d+1,hd0,h2,Nat.succ_pos _,by omega,rfl⟩,dvd_mul_of_dvd_left hpd _⟩⟩

theorem left_tags {N k w : ℕ} (e : N = k+w) (hw : w ≤ k) (hw0 : 0 < w)
    (hs : N ≤ w^2) : (tags k ((w+1)/2) w).card*k ≤ 3*globalCount N k := by
  let t := (w+1)/2
  have ht : t ≤ k := by dsimp [t]; omega
  have ht' : 2*(t-1) < w := by dsimp [t]; omega
  have hy : k^2/N ≤ k-t := by
    have h : k^2/N < k-t+1 := by
      rw [Nat.div_lt_iff_lt_mul (show 0 < N by omega)]
      have he : (k-t+1)+(t-1)=k := by dsimp [t]; omega
      nlinarith only [e,congrArg (· * k) e,congrArg (· * N) he,
        Nat.mul_le_mul_left (t-1) (show N ≤ 2*k by omega),
        Nat.mul_lt_mul_of_pos_right ht' (show 0 < k by omega)]
    omega
  unfold globalCount H
  apply incidence hw0 (fun p h => ⟨(tag_spec ht h).1,(tag_spec ht h).2.1⟩)
  · intro m hm
    obtain ⟨h1,h2⟩ := (mem_hits.mp hm).1
    refine ⟨h1,h2.trans_lt ?_⟩
    nlinarith only [Nat.pow_le_pow_left (show k ≤ w^2 by omega) 2,
      Nat.pow_pos hw0 (n:=4)]
  · intro p h
    obtain ⟨_,_,d,hd,hpd⟩ := tag_spec ht h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    have hd0 : 0 < d := by omega
    apply le_trans (show k ≤ (Ioc 0 k).card by simp)
    refine card_le_card_of_injOn (fun j => d*j) ?_ (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left hd0 eq)
    intro j hj
    obtain ⟨hj0,hj1⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_hits.mpr ⟨⟨Nat.mul_pos hd0 hj0,by nlinarith [Nat.mul_le_mul h2 hj1]⟩,
      d,by omega,h2,dvd_mul_right _ _⟩,dvd_mul_of_dvd_left hpd _⟩

end Window
