import Window.Middle.Log

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical
def U (P : Finset ℕ) := ∏ p ∈ P, (p:ℝ)/(p-1)
def primes (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p
def basis (P : Finset ℕ) (X : ℕ) := (Ioc 0 X).filter
  (fun m => ∀ q : ℕ, q.Prime → q ∣ m → q ∈ P)
def harmonicP (P : Finset ℕ) (X : ℕ) := ∑ m ∈ basis P X, (1:ℝ)/m
def weightedP (P : Finset ℕ) (X : ℕ) := ∑ m ∈ basis P X, (lg X-lg m)/m
def logCost (P : Finset ℕ) := ∑ p ∈ P, lg p / ((p:ℝ)-1)

theorem basis_row {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (X : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ basis (insert p P) X, f m = (∑ m ∈ basis P X, f m) +
      ∑ i ∈ basis (insert p P) (X/p), f (i*p) := by
  let Q := insert p P
  rw [← sum_filter_add_sum_filter_not (basis Q X) (fun m => p ∣ m),add_comm]
  congr 1
  · have he : ((basis Q X).filter (fun m => ¬p ∣ m)) = basis P X := by
      ext m
      simp only [basis,mem_filter]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3⟩
        refine ⟨h1,fun q hq hd => ?_⟩
        exact (mem_insert.mp (h2 q hq hd)).resolve_left (fun e => h3 (e ▸ hd))
      · rintro ⟨h1,h2⟩
        exact ⟨⟨h1,fun q hq hd => mem_insert_of_mem (h2 q hq hd)⟩,fun h => hn (h2 _ hp h)⟩
    rw [he]
  · symm
    apply sum_bij (fun j _ => j*p)
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      obtain ⟨hj0,hju⟩ := mem_Ioc.mp h1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hj0 hp.pos,
        (Nat.le_div_iff_mul_le hp.pos).mp hju⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq hd
      rcases hq.dvd_mul.mp hd with hu|hu
      · exact h2 q hq hu
      · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hu))
    · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_right hp.pos eq
    · intro m hm
      obtain ⟨hh,hd⟩ := mem_filter.mp hm
      obtain ⟨hi,hq⟩ := mem_filter.mp hh
      obtain ⟨h0,hx⟩ := mem_Ioc.mp hi
      exact ⟨m/p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) hp.pos,
        Nat.div_le_div_right hx⟩,fun q hqp hqd => hq q hqp (dvd_trans hqd
        (Nat.div_dvd_of_dvd hd))⟩,Nat.div_mul_cancel hd⟩
    · intros; rfl

private theorem basis_empty {X : ℕ} (hx : 0 < X) : basis ∅ X = {1} := by
  ext m
  rw [basis,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hm,h⟩
    by_contra! bad
    exact notMem_empty _ (h m.minFac (Nat.minFac_prime bad) (Nat.minFac_dvd _))
  · rintro rfl
    exact ⟨mem_Ioc.mpr ⟨by decide,hx⟩, fun _ hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩

theorem U_ge {P : Finset ℕ} (h : primes P) : 1 ≤ U P := by
  apply one_le_prod₀
  intro p hp
  have hp' : (1:ℝ) < p := by exact_mod_cast (h p hp).one_lt
  exact (one_le_div (by linarith : (0:ℝ)<p-1)).mpr (by linarith)

theorem U_insert {p : ℕ} {P : Finset ℕ} (hn : p ∉ P) :
    U (insert p P) = (p:ℝ)/(p-1)*U P := prod_insert hn

private theorem U_rel {p : ℕ} {P : Finset ℕ} (hp : p.Prime) (hn : p ∉ P) :
    U (insert p P)*(1-1/(p:ℝ)) = U P := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  rw [U_insert hn]; field_simp

theorem harmonicP_upper {P : Finset ℕ} {X : ℕ} (hx : 0 < X) (h : primes P) :
    harmonicP P X ≤ U P := by
  induction P using Finset.induction_on with
  | empty => simp [harmonicP,basis_empty hx,U]
  | @insert p P hn ih =>
    have hp := h p (mem_insert_self _ _)
    have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    let Q := insert p P
    have hle : harmonicP Q X ≤ U P + harmonicP Q X / p := by
      conv_lhs => rw [harmonicP,basis_row hp hn]
      apply add_le_add (ih (fun q hq => h q (mem_insert_of_mem hq)))
      rw [div_eq_mul_inv,harmonicP,sum_mul]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=basis Q (X/p))
        (fun m hm => mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hm).1).1,
          (mem_Ioc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self _ _)⟩,(mem_filter.mp hm).2⟩)
        (fun _ _ _ => by positivity))
      exact le_of_eq (sum_congr rfl fun _ _ => by simp [mul_inv_rev,mul_comm])
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1-1/p by rw [one_div]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h1))
    rw [U_rel hp hn]
    dsimp [Q] at hle
    rw [div_eq_mul_inv] at hle
    rw [one_div]; linarith

theorem basis_mono (P : Finset ℕ) {Y X : ℕ} (h : Y ≤ X) :
    basis P Y ⊆ basis P X := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2.trans h⟩,h2⟩

private theorem weighted_step {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (X : ℕ) (hx : 0 < X) (h : primes (insert p P)) :
    weightedP P X + (weightedP (insert p P) X - lg p * U (insert p P))/p ≤
      weightedP (insert p P) X := by
  let Q := insert p P
  let f (m : ℕ) := (lg X-lg m-lg p)/m
  have h1 : weightedP Q X - lg p * U Q ≤ ∑ i ∈ basis Q X, f i := by
    calc
      _ ≤ weightedP Q X - lg p * harmonicP Q X :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (harmonicP_upper hx h) (lg_nn p)) _
      _ = _ := by
        unfold harmonicP weightedP
        rw [mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by dsimp [f]; ring
  have h2 : ∑ i ∈ basis Q X, f i ≤ ∑ i ∈ basis Q (X/p), f i := by
    have hs := basis_mono Q (Nat.div_le_self X p)
    apply le_of_sub_nonpos
    rw [← eq_sub_of_add_eq (sum_sdiff (f:=f) hs)]
    apply sum_nonpos
    intro i hi
    obtain ⟨h3,h4⟩ := mem_sdiff.mp hi
    obtain ⟨h5,h6⟩ := mem_filter.mp h3
    have hi0 := (mem_Ioc.mp h5).1
    have hl : X/p < i := lt_of_not_ge (fun hi' =>
      h4 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi0,hi'⟩,h6⟩))
    have hlg := lg_mono hx ((Nat.div_lt_iff_lt_mul hp.pos).mp hl).le
    rw [lg_mul hi0 hp.pos] at hlg
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  conv_rhs => rw [weightedP,basis_row hp hn]
  apply add_le_add le_rfl
  apply le_trans (div_le_div_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg p))
  rw [div_eq_mul_inv,sum_mul]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have hi0 := (mem_Ioc.mp (mem_filter.mp hi).1).1
  simp only [f,lg_mul hi0 hp.pos,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem weighted_lower {P : Finset ℕ} {X : ℕ} (hx : 0 < X) (h : primes P) :
    (lg X - logCost P) * U P ≤ weightedP P X := by
  induction P using Finset.induction_on with
  | empty => simp [weightedP,basis_empty hx,U,logCost,lg]
  | @insert p P hn ih =>
    have hp := h p (mem_insert_self _ _)
    have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ)<p := by linarith
    have hp1 : (0:ℝ)<p-1 := by linarith
    have he := weighted_step hp hn X hx h
    have hi := ih (fun q hq => h q (mem_insert_of_mem hq))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1-1/p by rw [one_div]; exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h1))
    rw [mul_assoc,U_rel hp hn,logCost,sum_insert hn]
    have hrel : lg p / (p-1) * U P = lg p * U (insert p P) / p := by
      rw [U_insert hn]; field_simp
    unfold logCost at hi
    simp only [div_eq_mul_inv] at he hrel hi ⊢
    linarith only [he,hrel,hi]

theorem primesLE (z : ℕ) : primes z.primesLE := fun _ h => (Nat.mem_primesLE.mp h).2

theorem U_lower {z : ℕ} (hz : 0 < z) : lg (z+1) ≤ U z.primesLE := by
  have he : basis z.primesLE z = Ioc 0 z := by
    apply filter_true_of_mem
    intro m hm p hp hd
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 hd).trans h2,hp⟩
  have hu := harmonicP_upper hz (primesLE z)
  rw [harmonicP,he] at hu
  exact (harmonic_logs z).1.trans hu

theorem log_cost_bound (z : ℕ) : logCost z.primesLE ≤ 4*lg z := by
  calc
    _ ≤ ∑ p ∈ z.primesLE, 2*(lg p/p) := by
      refine sum_le_sum fun p hp => ?_
      have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have h0 : (0:ℝ)<p := by linarith
      have h1 : (0:ℝ)<p-1 := by linarith
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right h (lg_nn p)]
    _ ≤ _ := by rw [← mul_sum]; linarith only [log_prime_sum z]

theorem U_upper {z : ℕ} (hz : 2 ≤ z) : U z.primesLE ≤ 20*lg z := by
  have hz0 : 0 < z := by omega
  have hl := lg_pos hz
  have hx : 0 < z^8 := by positivity
  have hp := U_ge (primesLE z)
  have h1 := weighted_lower hx (primesLE z)
  have h2 : weightedP z.primesLE (z^8) ≤ lg (z^8)*(1+lg (z^8)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_logs (z^8)).2 (lg_nn _))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show basis z.primesLE (z^8) ⊆ Ioc 0 (z^8) from filter_subset _ _)
      (fun i _ _ => mul_nonneg (lg_nn _) (by positivity)))
    refine sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (sub_le_self _ (lg_nn i)) (by positivity)
  have h3 := le_trans h1 h2
  rw [lg_pow] at h3
  norm_num at h3
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [h3,mul_le_mul_of_nonneg_right (log_cost_bound z) (show 0 ≤ U z.primesLE by linarith),
    mul_le_mul_of_nonneg_right (lg_half hz) hl.le]

end
end Window.Middle
