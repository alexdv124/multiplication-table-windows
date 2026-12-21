import Window.Middle.Proof

open Finset
open scoped Classical

/-- Full comparison with both finite sets displayed. The lower bound on d
    has no floor convention. The constant is fixed before N and k. -/
theorem multiplication_window :
    ∃ C : ℝ, 0 < C ∧ ∀ N k : ℕ, 0 < k → k < N →
      let products := (Ioc (k^2) ((k+1)^2)).filter fun m =>
        ∃ a b : ℕ, 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N ∧ m = a*b
      let globalHits := (Icc 1 (2*k^2)).filter fun m =>
        ∃ d : ℕ, k^2 < d*N ∧ d ≤ k ∧ d ∣ m
      let reference := ((2*(k:ℝ)+1) * globalHits.card) / (2*(k:ℝ)^2)
      reference / C ≤ products.card ∧ (products.card : ℝ) ≤ C * reference := by
  obtain ⟨C,hC,h⟩ := Window.all_windows
  refine ⟨C,hC,?_⟩
  intro N k hk hn
  have hN : 0 < N := hk.trans hn
  have hd : 0 < 2*(k:ℝ)^2 := by positivity
  have hg : ((Icc 1 (2*k^2)).filter fun m =>
        ∃ d : ℕ, k^2 < d*N ∧ d ≤ k ∧ d ∣ m).card = Window.globalCount N k := by
    unfold Window.globalCount Window.H Window.hits
    apply congrArg Finset.card
    ext m
    simp only [mem_filter,mem_Icc,mem_Ioc,zero_add,Window.inBand,Nat.div_lt_iff_lt_mul hN]
    rfl
  dsimp only
  rw [hg]
  change (_ / C ≤ (Window.R N k : ℝ) ∧ (Window.R N k:ℝ) ≤ _)
  obtain ⟨h1,h2⟩ := h N k hk hn
  constructor
  · rw [div_le_iff₀ hC,div_le_iff₀ hd]
    linarith only [h2]
  · rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith only [h1]
