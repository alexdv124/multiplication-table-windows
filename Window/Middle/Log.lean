import Window.Middle.Box

import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Window.Middle
open Finset
noncomputable section

open Real

def lg (n : ℕ) := log (n:ℝ)
theorem lg_nn (n : ℕ) : 0 ≤ lg n := log_natCast_nonneg _
theorem lg_pos {n : ℕ} (hn : 1 < n) : 0 < lg n := log_pos (by exact_mod_cast hn)
theorem lg_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : lg m ≤ lg n :=
  log_le_log (by positivity) (by exact_mod_cast h)
theorem lg_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : lg (m*n) = lg m + lg n := by
  simp only [lg,Nat.cast_mul,log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
theorem lg_pow (m j : ℕ) : lg (m^j) = j * lg m := by simp [lg,log_pow]
theorem lg_le {n : ℕ} (hn : 0 < n) : lg n ≤ n-1 :=
  log_le_sub_one_of_pos (by positivity)

theorem lg_inv {n : ℕ} (hn : 0 < n) : 1 - 1/(n:ℝ) ≤ lg n := by
  have he := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (n:ℝ)⁻¹)
  rw [log_inv] at he
  unfold lg
  rw [one_div]; linarith

theorem lg_half {n : ℕ} (hn : 2 ≤ n) : 1 ≤ 2*lg n := by
  have h := lg_inv (by decide : 0 < 2)
  have := lg_mono (by decide : 0 < 2) hn
  norm_num at h
  linarith

theorem harmonic_logs (n : ℕ) :
    lg (n+1) ≤ ∑ i ∈ Ioc 0 n, (1:ℝ)/i ∧
    ∑ i ∈ Ioc 0 n, (1:ℝ)/i ≤ 1 + lg n := by
  induction n with
  | zero => simp [lg]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    constructor
    · have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1+1)/(n+1))
      rw [log_div (by positivity) (by positivity)] at h
      rw [show ((n:ℝ)+1+1)/(n+1) = 1+1/(n+1) by field_simp] at h
      unfold lg at *
      push_cast at *
      linarith only [h,ih.1]
    · by_cases h0 : n = 0
      · simp [h0,lg]
      have hpos := Nat.pos_of_ne_zero h0
      have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (n:ℝ)/(n+1))
      rw [log_div (by positivity) (by positivity)] at h
      rw [show (n:ℝ)/(n+1) = 1-1/(n+1) by field_simp; ring] at h
      unfold lg at *
      push_cast at *
      linarith only [h,ih.2]

theorem log_prime_sum (z : ℕ) :
    ∑ p ∈ z.primesLE, lg p / p ≤ 2*lg z := by
  by_cases hz0 : z = 0
  · rw [show z.primesLE = ∅ by ext p; rw [Nat.mem_primesLE]; simp [hz0]; rintro rfl; decide]
    simp [hz0,lg]
  have hz := Nat.pos_of_ne_zero hz0
  have row (m : ℕ) (hm : m ∈ Ioc 0 z) :
      ∑ p ∈ z.primesLE, (if p ∣ m then lg p else 0) ≤ lg z := by
    obtain ⟨hm0,hmz⟩ := mem_Ioc.mp hm
    rw [← sum_filter]
    have sub : (z.primesLE.filter (· ∣ m)) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp h1).2,h2,hm0.ne'⟩
    apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => lg_nn i)).trans
    have hle := (Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)).trans hmz
    have hpos : ∀ p ∈ m.primeFactors, 0 < p := fun _ h => (Nat.prime_of_mem_primeFactors h).pos
    have he := lg_mono (prod_pos hpos) hle
    unfold lg at *
    rwa [Nat.cast_prod,log_prod (fun p h => by exact_mod_cast (hpos p h).ne')] at he
  have hi := sum_le_sum row
  rw [sum_comm,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<z by positivity)
  rw [mul_sum]
  apply le_trans _ (show 2*∑ p ∈ z.primesLE, ∑ m ∈ Ioc 0 z,
        (if p ∣ m then lg p else 0) ≤ (z:ℝ)*(2*lg z) by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpz,hp⟩ := Nat.mem_primesLE.mp hp
  have hp0 := hp.pos
  have hc : ((Ioc 0 z).filter (p ∣ ·)).card = z/p := by simpa using card_mul 0 z p hp0
  rw [← sum_filter,sum_const,hc,nsmul_eq_mul]
  have he : z ≤ 2*(z/p)*p := by
    have := (Nat.le_div_iff_mul_le hp0).mpr (by simpa using hpz : 1*p ≤ z)
    nlinarith [Nat.lt_mul_div_succ z hp0,Nat.mul_le_mul_right p this]
  have he' : (z:ℝ) ≤ 2*((z/p:ℕ):ℝ)*p := by exact_mod_cast he
  calc
    _ ≤ 2*((z/p:ℕ):ℝ)*p * (lg p / p) :=
      mul_le_mul_of_nonneg_right he' (div_nonneg (lg_nn _) (by positivity))
    _ = _ := by field_simp

end
end Window.Middle
