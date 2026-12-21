import Window.Middle.Floors

import Window.Sieve

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical

/-- m = a*i*v, d divides i, e divides v. -/
def admitted (a d e m i : ℕ) (P : Finset ℕ) :=
  d ∣ i ∧ a*i*e ∣ m ∧ free P (m/a)

structure Data where
  lo : ℕ
  k : ℕ
  a : ℕ
  x : ℕ
  h : ℕ

def box (D : Data) (P : Finset ℕ) (d e : ℕ) :=
  ∑ m ∈ Ioc D.x (D.x+D.h), ∑ i ∈ support D.lo D.k D.a.divisors,
    if admitted D.a d e m i P then (1:ℝ) else 0

theorem box_nn (D : Data) (P : Finset ℕ) (d e : ℕ) : 0 ≤ box D P d e := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

theorem box_mono (D : Data) (d e : ℕ) {P Q : Finset ℕ} (h : P ⊆ Q) :
    box D Q d e ≤ box D P d e := by
  refine sum_le_sum fun m _ => sum_le_sum fun i _ => ?_
  by_cases hx : admitted D.a d e m i Q
  · have hy : admitted D.a d e m i P :=
      ⟨hx.1,hx.2.1,fun p hp => hx.2.2 p (h hp)⟩
    simp [hx,hy]
  · rw [ite_eq_right hx]; split <;> simp

theorem box_empty (D : Data) {d e : ℕ} (he : 0 < e) :
    box D ∅ d e = lattice D.lo D.k D.a d e D.x D.h := by
  unfold box lattice
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hi0 := (mem_Ioc.mp (subset_support hi)).1
  obtain ⟨s,hs,_⟩ := in_support.mp hi
  have ha := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hs).2
  have hpos := Nat.mul_pos (Nat.mul_pos ha hi0) he
  by_cases hd : d ∣ i
  · simp only [admitted,free,notMem_empty,IsEmpty.forall_iff,implies_true,and_true,
      hd,true_and,pairTerm,ite_true]
    rw [sum_boole,card_mul _ _ _ hpos, Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _))]
  · simp [admitted,pairTerm,hd]

private theorem prime_step {p d e a i m : ℕ} (P : Finset ℕ)
    (hp : p.Prime) (hd : ¬p ∣ d) (he : ¬p ∣ e) :
    (if admitted a d e m i (insert p P) then (1:ℝ) else 0) =
      (if admitted a d e m i P then (1:ℝ) else 0) -
      (if admitted a (p*d) e m i P then (1:ℝ) else 0) -
      (if admitted a d (p*e) m i P then (1:ℝ) else 0) +
      (if admitted a (p*d) (p*e) m i P then (1:ℝ) else 0) := by
  have h1 : p*d ∣ i ↔ d ∣ i ∧ p ∣ i :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_left _ _) h,dvd_trans (dvd_mul_right _ _) h⟩,
      fun h => (hp.coprime_iff_not_dvd.mpr hd).mul_dvd_of_dvd_of_dvd h.2 h.1⟩
  have h2 : a*i*(p*e) ∣ m ↔ a*i*e ∣ m ∧ p ∣ m/(a*i) := by
    constructor
    · intro h
      have ha := dvd_trans (dvd_mul_right _ _) h
      exact ⟨(Nat.dvd_div_iff_mul_dvd ha).mp
        (dvd_trans (dvd_mul_left _ _) ((Nat.dvd_div_iff_mul_dvd ha).mpr h)),
        dvd_trans (dvd_mul_right _ _) ((Nat.dvd_div_iff_mul_dvd ha).mpr h)⟩
    · intro h
      have ha := dvd_trans (dvd_mul_right _ _) h.1
      rw [← Nat.dvd_div_iff_mul_dvd ha]
      exact (hp.coprime_iff_not_dvd.mpr he).mul_dvd_of_dvd_of_dvd h.2
        ((Nat.dvd_div_iff_mul_dvd ha).mpr h.1)
  have h3 : free (insert p P) (m/a) ↔ ¬p ∣ m/a ∧ free P (m/a) := by simp [free]
  simp only [admitted,h1,h2,h3]
  by_cases hm : a*i*e ∣ m
  · have ha : a*i ∣ m := dvd_trans (dvd_mul_right _ _) hm
    have hi := (Nat.dvd_div_iff_mul_dvd (dvd_trans (dvd_mul_right _ _) ha)).mpr ha
    have ht : p ∣ m/a ↔ p ∣ i ∨ p ∣ m/(a*i) := by
      rw [← Nat.div_div_eq_div_mul,← hp.dvd_mul,Nat.mul_div_cancel' hi]
    simp only [ht,hm,true_and]
    by_cases h0 : d ∣ i <;> by_cases h4 : free P (m/a) <;>
      by_cases h5 : p ∣ i <;> by_cases h6 : p ∣ m/(a*i) <;> simp [h0,h4,h5,h6]
  · simp [hm]

theorem box_step (D : Data) (P : Finset ℕ) {d e p : ℕ}
    (hp : p.Prime) (hd : ¬p ∣ d) (he : ¬p ∣ e) :
    box D (insert p P) d e = box D P d e - box D P (p*d) e -
      box D P d (p*e) + box D P (p*d) (p*e) := by
  unfold box
  simp only [prime_step P hp hd he,sum_add_distrib,sum_sub_distrib]

theorem box_at_one (D : Data) (P : Finset ℕ) :
    box D P 1 1 = ∑ m ∈ Ioc D.x (D.x+D.h),
      if D.a ∣ m ∧ free P (m/D.a) then pairWeight (band D.lo D.k) (oneHit ℝ) D.a (m/D.a)
      else 0 := by
  apply sum_congr rfl
  intro m hm
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  by_cases h : D.a ∣ m ∧ free P (m/D.a)
  · have hq : 0 < m/D.a := Nat.div_pos (Nat.le_of_dvd hp h.1) (Nat.pos_of_dvd_of_pos h.1 hp)
    rw [ite_eq_left h,pairWeight]
    have he (i : ℕ) : admitted D.a 1 1 m i P ↔ i ∈ (m/D.a).divisors := by
      simp [admitted,h.2,Nat.mem_divisors,hq.ne',Nat.dvd_div_iff_mul_dvd h.1]
    simp only [weight_indicator,he,sum_ite_mem,inter_comm (support _ _ _)]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i _
    exact ite_eq_right fun hu =>
      h ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hu.2.1,hu.2.2⟩

def small (A Z : ℕ) := (Ioc 0 A).filter (Smooth Z)

theorem reindex {A Z lo k x h : ℕ} {F : ℕ → ℕ → Prop} (Q : ℕ → Finset ℕ)
    (hf : ∀ a b, F a b ↔ a ≤ A ∧ Smooth Z a ∧ free (Q a) b) :
    total (band lo k) (oneHit ℝ) F x h =
      ∑ a ∈ small A Z, box ⟨lo,k,a,x,h⟩ (Q a) 1 1 := by
  simp only [box_at_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  have he : m.divisors.filter (fun a => F a (m/a)) =
        (small A Z).filter (fun a => a ∣ m ∧ free (Q a) (m/a)) := by
    ext a
    simp only [mem_filter,hf,small,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun ⟨⟨hd,_⟩,hl,hs,hq⟩ => ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hp,hl⟩,hs⟩,hd,hq⟩,
      fun ⟨⟨⟨_,hl⟩,hs⟩,hd,hq⟩ => ⟨⟨hd,hp.ne'⟩,hl,hs,hq⟩⟩
  unfold mass
  rw [← sum_filter,← sum_filter,he]

end
end Window.Middle
