import Window.Primes
import Mathlib.Data.Nat.Choose.Sum

namespace Window
open Finset
open scoped Classical

def upperBlock (b r : ℕ) : ℤ :=
  ∑ j ∈ range (2*r+1), (-1:ℤ)^j * (b.choose j : ℤ)
def missedBlock (b r : ℕ) : ℤ := b.choose (2*r+1)

theorem single_block (b r : ℕ) :
    0 ≤ upperBlock b r - (if b = 0 then 1 else 0) ∧
    upperBlock b r - (if b = 0 then 1 else 0) ≤ missedBlock b r := by
  cases b with
  | zero =>
    have he : upperBlock 0 r = 1 := by
      unfold upperBlock
      rw [sum_eq_single 0]
      · simp
      · intro j _ hn
        cases j with
        | zero => contradiction
        | succ j => simp
      · simp
    simp [he,missedBlock]
  | succ b =>
    have h : upperBlock (b+1) r = (b.choose (2*r) : ℤ) := by
      rw [upperBlock,Int.alternating_sum_range_choose_eq_choose,pow_mul]
      norm_num
    rw [h,missedBlock,Nat.choose_succ_succ]
    simp

/-- Each block i is truncated at the even degree 2 * (18 + i). -/
def hiPoly (S : Finset ℕ) (b : ℕ → ℕ) : ℤ :=
  ∏ i ∈ S, upperBlock (b i) (18+i)

def loPoly (S : Finset ℕ) (b : ℕ → ℕ) : ℤ :=
  hiPoly S b - ∑ i ∈ S, missedBlock (b i) (18+i) * hiPoly (S.erase i) b

/-- The lower polynomial is signed. One nonempty block already suffices to
    dominate the whole upper product by a single correction term. -/
theorem block_sieve (S : Finset ℕ) (b : ℕ → ℕ) :
    loPoly S b ≤ (if ∀ i ∈ S, b i = 0 then 1 else 0) ∧
    (if ∀ i ∈ S, b i = 0 then 1 else 0) ≤ hiPoly S b := by
  have nn (T : Finset ℕ) : 0 ≤ hiPoly T b := by
    apply prod_nonneg
    intro i _
    have hh := (single_block (b i) (18+i)).1
    split at hh <;> omega
  by_cases h : ∀ i ∈ S, b i = 0
  · have he : hiPoly S b = 1 := by
      apply prod_eq_one
      intro i hi
      have hh := single_block (b i) (18+i)
      rw [h i hi,missedBlock,Nat.choose_zero_succ] at hh
      simp at hh
      rw [h i hi]
      omega
    rw [ite_eq_left h,loPoly,he]
    exact ⟨sub_le_self _ (sum_nonneg fun _ _ => mul_nonneg (by unfold missedBlock; positivity)
      (nn _)),le_rfl⟩
  rw [ite_eq_right h,loPoly,sub_nonpos]
  push Not at h
  obtain ⟨i,hi,hb⟩ := h
  refine ⟨?_,nn S⟩
  apply le_trans _ (single_le_sum (fun j _ => mul_nonneg
    (show 0 ≤ missedBlock (b j) (18+j) by unfold missedBlock; positivity) (nn (S.erase j))) hi)
  have h1 := (single_block (b i) (18+i)).2
  rw [ite_eq_right hb,sub_zero] at h1
  exact (mul_prod_erase S (fun j => upperBlock (b j) (18+j)) hi).symm.le.trans
    (mul_le_mul_of_nonneg_right h1 (nn _))

def free (Q : Finset ℕ) (m : ℕ) := ∀ p ∈ Q, ¬p ∣ m
def population (Q : Finset ℕ) (index : ℕ → ℕ) (m i : ℕ) :=
  (Q.filter (fun p => index p = i ∧ p ∣ m)).card

theorem free_iff (Q : Finset ℕ) (index : ℕ → ℕ) (m : ℕ) :
    free Q m ↔ ∀ i ∈ Q.image index, population Q index m i = 0 := by
  constructor
  · intro h i _
    rw [population,card_eq_zero,filter_eq_empty_iff]
    exact fun p hp he => h p hp he.2
  · intro h p hp hd
    have he := h _ (mem_image_of_mem index hp)
    rw [population,card_eq_zero,filter_eq_empty_iff] at he
    exact he hp ⟨rfl,hd⟩

def poly (P : Finset ℕ → (ℕ → ℕ) → ℤ) (Q : Finset ℕ) (index : ℕ → ℕ) (m : ℕ) :=
  P (Q.image index) (population Q index m)

theorem sieve_at (Q : Finset ℕ) (index : ℕ → ℕ) (m : ℕ) :
    poly loPoly Q index m ≤ (if free Q m then 1 else 0) ∧
    (if free Q m then 1 else 0) ≤ poly hiPoly Q index m := by
  simp only [free_iff Q index,poly]
  exact block_sieve _ _

end Window
