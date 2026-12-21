import Window.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Window
open Finset

def Smooth (Z a : ℕ) := ∀ p : ℕ, p.Prime → p ∣ a → p ≤ Z
def Rough (Z b : ℕ) := ∀ p : ℕ, p.Prime → p ∣ b → Z < p
def Ordered (a b : ℕ) :=
  ∀ p q : ℕ, p.Prime → p ∣ a → q.Prime → q ∣ b → p ≤ q

def Full (A Z a b : ℕ) := a ≤ A ∧ Smooth Z a ∧ Rough Z b

def Allowed (A Z a b : ℕ) :=
  a ≤ A ∧ Smooth Z a ∧ (Rough Z b ∨ (A < a*Z ∧ Ordered a b))

private theorem split_aux (A Z : ℕ) (b : ℕ) (hb : 0 < b)
    (a : ℕ) (ha : 0 < a) (haA : a ≤ A) (hs : Smooth Z a) (hsort : Ordered a b) :
    ∃ u v : ℕ, u*v = a*b ∧ Allowed A Z u v := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hrough : Rough Z b
    · exact ⟨a,b,rfl,haA,hs,.inl hrough⟩
    unfold Rough at hrough
    push Not at hrough
    obtain ⟨p,hp,hpd,hpz⟩ := hrough
    have hb1 : b ≠ 1 := by
      intro h
      exact hp.ne_one (Nat.eq_one_of_dvd_one (h ▸ hpd))
    let q := b.minFac
    have hq : q.Prime := Nat.minFac_prime hb1
    have hqb : q ∣ b := Nat.minFac_dvd b
    have hqz : q ≤ Z := (Nat.minFac_le_of_dvd hp.two_le hpd).trans hpz
    by_cases hcut : a*q ≤ A
    · have hdiv := Nat.div_dvd_of_dvd hqb
      have hprec : Ordered (a*q) (b/q) := by
        intro r s hr hrd hsp hsd
        have hsb := dvd_trans hsd hdiv
        rcases hr.dvd_mul.mp hrd with hd | hd
        · exact hsort r s hr hd hsp hsb
        · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hd]
          exact Nat.minFac_le_of_dvd hsp.two_le hsb
      have hs' : Smooth Z (a*q) := by
        intro r hr hrd
        rcases hr.dvd_mul.mp hrd with hd | hd
        · exact hs r hr hd
        · exact (Nat.le_of_dvd hq.pos hd).trans hqz
      obtain ⟨u,v,eq,hu⟩ := ih (b/q) (Nat.div_lt_self hb hq.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hb hqb) hq.pos) (a*q)
        (Nat.mul_pos ha hq.pos) hcut hs' hprec
      exact ⟨u,v,eq.trans (by rw [Nat.mul_assoc,Nat.mul_div_cancel' hqb]),hu⟩
    · exact ⟨a,b,rfl,haA,hs,.inr ⟨(Nat.lt_of_not_ge hcut).trans_le
          (Nat.mul_le_mul_left a hqz),hsort⟩⟩

theorem split_exists {A m : ℕ} (Z : ℕ) (hA : 0 < A) (hm : 0 < m) :
    ∃ a ∈ m.divisors, Allowed A Z a (m/a) := by
  have hs : Smooth Z 1 := fun _ hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  have ht : Ordered 1 m := fun _ _ hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  obtain ⟨a,b,h,hf⟩ := split_aux A Z m hm 1 (by decide) hA hs ht
  rw [Nat.one_mul] at h
  have ha : 0 < a := Nat.pos_of_dvd_of_pos ⟨b,h.symm⟩ hm
  exact ⟨a,Nat.mem_divisors.mpr ⟨⟨b,h.symm⟩,hm.ne'⟩, by
    rw [← h,Nat.mul_div_cancel_left _ ha]; exact hf⟩

/-- Smooth times rough has a unique smooth component, even for prime powers. -/
theorem full_unique {A Z m a b : ℕ} (ha : a ∣ m) (hb : b ∣ m)
    (fa : Full A Z a (m/a)) (fb : Full A Z b (m/b)) : a = b := by
  have aux : ∀ x y : ℕ, x ∣ m → y ∣ m → Full A Z x (m/x) → Full A Z y (m/y) → x ∣ y := by
    intro x y hx hy fx fy
    have hc : x.Coprime (m/y) := Nat.coprime_of_dvd (by
      intro p hp hd he
      exact (not_lt_of_ge (fx.2.1 p hp hd)) (fy.2.2 p hp he))
    exact hc.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' hy]; exact hx)
  exact Nat.dvd_antisymm (aux a b ha hb fa fb) (aux b a hb ha fb fa)

private theorem divs_step {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    (p*b).divisors.card ≤ 2*b.divisors.card := by
  have hsub : (p*b).divisors ⊆ b.divisors ∪ b.divisors.image (p * ·) := by
    intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    have hm := Nat.mem_divisors.mpr ⟨hy,hb.ne'⟩
    rcases (Nat.dvd_prime hp).mp hx with rfl | rfl
    · rw [one_mul]
      exact mem_union_left _ hm
    · exact mem_union_right _ (mem_image.mpr ⟨_,hm,rfl⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

theorem rough_divisors {Z L b : ℕ} (hb : 0 < b) (hr : Rough Z b)
    (h : b < (Z+1)^L) : b.divisors.card ≤ 2^L := by
  induction L generalizing b with
  | zero => simp at h; omega
  | succ L ih =>
    by_cases he : b=1
    · rw [he, Nat.divisors_one,card_singleton]; exact Nat.one_le_pow _ _ (by decide)
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime he
    have hd : p ∣ b := Nat.minFac_dvd _
    have hq := Nat.div_pos (Nat.le_of_dvd hb hd) hp.pos
    have hq' : Rough Z (b/p) := fun q hpr hd' =>
      hr q hpr (dvd_trans hd' (Nat.div_dvd_of_dvd hd))
    have hh : b/p < (Z+1)^L := by
      by_contra! bad
      rw [pow_succ'] at h
      have hmul := Nat.mul_le_mul (show Z+1 ≤ p from hr p hp hd) bad
      rw [Nat.mul_div_cancel' hd] at hmul
      exact not_le.mpr h hmul
    have e := divs_step hp hq
    rw [Nat.mul_div_cancel' hd] at e
    rw [pow_succ']
    exact e.trans (Nat.mul_le_mul_left 2 (ih hq hq' hh))
end Window
