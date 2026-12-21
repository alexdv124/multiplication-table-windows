import Window.Middle.Exceptions

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical

private theorem slide {a b : ℕ} (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (j : ℕ) :
    |(∑ i ∈ Ioc a b, f (i+j)) - ∑ i ∈ Ioc a b, f i| ≤ 2*j := by
  rw [show Ioc a b = Ico (a+1) (b+1) by ext; simp]
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  simp only [add_assoc]
  exact shift (fun i => f (a+(1+i))) (fun _ => hf _) _ _

private theorem average {a b B : ℕ} (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (B:ℝ)*|∑ i ∈ Ioc a b, f i| ≤
      (∑ i ∈ Ioc a b, |∑ j ∈ range B, f (i+j)|) + B*(2*(B:ℝ)) := by
  let z := ∑ i ∈ Ioc a b, f i
  have he : (B:ℝ)*z =
      (∑ i ∈ Ioc a b, ∑ j ∈ range B, f (i+j)) -
        ∑ j ∈ range B, ((∑ i ∈ Ioc a b, f (i+j)) - z) := by
    rw [sum_comm,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; ring
  change (B:ℝ)*|z| ≤ _
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) B), ← abs_mul, he]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) B)]
  apply (abs_sub _ _).trans
  refine add_le_add (abs_sum_le_sum_abs _ _) ((abs_sum_le_sum_abs _ _).trans (sum_cap ?_))
  intro j hj
  exact (slide f hf (a:=a) (b:=b) j).trans (by gcongr; exact (mem_range.mp hj).le)

private theorem blocks_bound {a b r k : ℕ} {T : ℝ} (hr : 1 ≤ r) (hk : 8*r^23 ≤ k)
    (hl : (k:ℝ)^2 ≤ T*r) (hu : T ≤ 2*(k:ℝ)^2) (hb : b ≤ k) :
    (r:ℝ)*(∑ i ∈ Ioc a b, |∑ j ∈ range (r^10), saw (val T (i+j))|) ≤
      25*k*((r^10:ℕ):ℝ) := by
  let B := r^10
  let bad := badStarts k r T
  have hk' : r^7 ≤ k := (Nat.pow_le_pow_right hr (show 7 ≤ 23 by decide)).trans (by omega)
  have ht : 0 ≤ T := nonneg_of_mul_nonneg_left (by linarith [sq_nonneg (k:ℝ)] : 0 ≤ T*r)
    (by positivity)
  have cap : (r:ℝ)*bad.card ≤ 16*k := by exact_mod_cast few_bad hr hk' hl hu
  have hcard : ((Ioc a b).card:ℝ) ≤ k := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : b-a ≤ k)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ Ioc a b, (9*(B:ℝ) + if i ∈ bad then (r:ℝ)*B else 0) := by
      refine sum_le_sum fun i hi => ?_
      by_cases h : i ∈ bad
      · rw [ite_eq_left h]
        apply le_add_of_nonneg_of_le (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (abs_sum_le_sum_abs _ _).trans
        exact (sum_cap (fun j _ => saw_le _)).trans (by simp [B])
      rw [ite_eq_right h,add_zero]
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
      have hn : ¬ (i*r < k ∨ resonance r T i) :=
        fun hh => h (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h1,h2.trans hb⟩,hh⟩)
      exact away hr hk (le_of_not_gt (fun e => hn (.inl e))) ht hu (fun e => hn (.inr e))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_mem,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      have hsize : (((Ioc a b ∩ bad).card):ℝ) ≤ bad.card := by exact_mod_cast card_le_card inter_subset_right
      change _ ≤ 25*(k:ℝ)*B
      calc
        _ ≤ (k:ℝ)*(9*B) + bad.card*((r:ℝ)*B) := by gcongr
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) B)]

/-- A power saving for every subinterval of the reciprocal phase. -/
theorem saw_bound {a b r k : ℕ} {T : ℝ} (hr : 1 ≤ r) (hk : 8*r^23 ≤ k)
    (hl : (k:ℝ)^2 ≤ T*r) (hu : T ≤ 2*(k:ℝ)^2) (hb : b ≤ k) :
    (r:ℝ)*|∑ i ∈ Ioc a b, saw (val T i)| ≤ 27*k := by
  let B := r^10
  have hn : (r:ℝ)*B ≤ k := by
    have he : r*B = r^11 := by dsimp [B]; ring
    exact_mod_cast (show r*B ≤ k by rw [he]; exact (Nat.pow_le_pow_right hr
      (show 11 ≤ 23 by decide)).trans (by omega))
  have h0 : 0 < (B:ℝ) := by unfold B; positivity
  have hv := average (a:=a) (b:=b) (B:=B) (fun i => saw (val T i)) (fun _ => saw_le _)
  apply le_of_mul_le_mul_right _ h0
  have he := blocks_bound (a:=a) hr hk hl hu hb
  dsimp [B] at *
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) r),he,
    mul_le_mul_of_nonneg_right hn h0.le]

end
end Window.Middle
