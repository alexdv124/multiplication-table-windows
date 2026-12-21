import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- Distinct products, with both endpoints and both factors explicit. -/
namespace Window
open Finset
open scoped Classical

def inTable (N m : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a ≤ N ∧ 0 < b ∧ b ≤ N ∧ m = a*b

def inBand (lo hi m : ℕ) : Prop :=
  ∃ d : ℕ, lo < d ∧ d ≤ hi ∧ d ∣ m

noncomputable def table (N k : ℕ) :=
  (Ioc (k^2) ((k+1)^2)).filter (inTable N)

noncomputable def hits (x h lo hi : ℕ) :=
  (Ioc x (x+h)).filter (inBand lo hi)

noncomputable def R (N k : ℕ) := (table N k).card
noncomputable def H (x lo hi : ℕ) := (hits 0 x lo hi).card
noncomputable def D (N k : ℕ) := (hits (k^2) (2*k) (k^2/N) k).card

@[simp] theorem mem_table {N k m : ℕ} :
    m ∈ table N k ↔ (k^2 < m ∧ m ≤ (k+1)^2) ∧ inTable N m := by
  simp [table]

@[simp] theorem mem_hits {x h lo hi m : ℕ} :
    m ∈ hits x h lo hi ↔ (x < m ∧ m ≤ x+h) ∧ inBand lo hi m := by
  simp [hits]

theorem hits_diff (x h lo hi : ℕ) :
    (hits x h lo hi).card = H (x+h) lo hi - H x lo hi := by
  have hsub : hits 0 x lo hi ⊆ hits 0 (x+h) lo hi := by
    intro m hm
    simp only [mem_hits] at hm ⊢
    exact ⟨by omega, hm.2⟩
  have eq : hits x h lo hi = hits 0 (x+h) lo hi \ hits 0 x lo hi := by
    ext m
    simp only [mem_sdiff, mem_hits]
    by_cases e : inBand lo hi m <;> simp [e]
    omega
  rw [eq, card_sdiff_of_subset hsub]
  rfl

theorem D_eq (N k : ℕ) :
    D N k = H (k^2+2*k) (k^2/N) k - H (k^2) (k^2/N) k :=
  hits_diff _ _ _ _

theorem top_mem {k N : ℕ} (h : k < N) : (k+1)^2 ∈ table N k := by
  exact mem_table.mpr ⟨⟨by nlinarith, le_rfl⟩,
    k+1, k+1, by omega, h, by omega, h, by ring⟩

theorem inTable_sort {N m : ℕ} (h : inTable N m) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ N ∧ m = a*b := by
  obtain ⟨a,b,ha,hA,hb,hB,rfl⟩ := h
  rcases le_total a b with hab | hab
  · exact ⟨a,b,ha,hab,hB,rfl⟩
  · exact ⟨b,a,hb,hab,hA,Nat.mul_comm a b⟩

/-- Number of multiples on the open-left interval is a difference of floors. -/
theorem card_mul (x h d : ℕ) (hd : 0 < d) :
    ((Ioc x (x+h)).filter (d ∣ ·)).card = (x+h)/d - x/d := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun u _ => u*d)
  · intro u hu
    simp only [mem_Ioc] at hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hu.1,
      (Nat.le_div_iff_mul_le hd).mp hu.2⟩, dvd_mul_left d u⟩
  · intro u _ v _ eq
    exact Nat.eq_of_mul_eq_mul_right hd eq
  · intro m hm
    obtain ⟨hx, hm'⟩ := mem_filter.mp hm
    obtain ⟨u, rfl⟩ := hm'
    rw [Nat.mul_comm] at hx ⊢
    exact ⟨u, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (mem_Ioc.mp hx).1,
      (Nat.le_div_iff_mul_le hd).mpr (mem_Ioc.mp hx).2⟩, rfl⟩

theorem card_mul_bounds (x h d : ℕ) (hd : 0 < d) :
    h/d ≤ ((Ioc x (x+h)).filter (d ∣ ·)).card ∧
    ((Ioc x (x+h)).filter (d ∣ ·)).card ≤ h/d + 1 := by
  rw [card_mul x h d hd]
  have hu : (x+h)/d < x/d + h/d + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    nlinarith [Nat.lt_mul_div_succ x hd, Nat.lt_mul_div_succ h hd]
  have hl : x/d + h/d ≤ (x+h)/d := by
    rw [Nat.le_div_iff_mul_le hd]
    nlinarith [Nat.mul_div_le x d, Nat.mul_div_le h d]
  have hn : 0 ≤ h/d := Nat.zero_le _
  omega

end Window
