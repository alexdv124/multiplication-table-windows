import Window.Middle.Dilation

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical
variable {lo k A Z r a b p j Y : ℕ}

def cost (p j : ℕ) := 4*((j:ℝ)+1)^3 / (p:ℝ)^j

private def polyCost (t : ℝ) := 8*t^3 + 48*t^2 + 144*t + 208

private theorem cost_sum (hp : p.Prime) (N : ℕ) :
    ∑ i ∈ Ioc 0 N, cost p i ≤ 408/(p:ℝ) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 := hp.pos
  have h : (∑ i ∈ Ioc 0 N, cost p i) + polyCost (N+1)/((p:ℝ)^(N+1)) ≤ 408/p := by
    induction N with
    | zero => norm_num [polyCost]
    | succ N ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le N),add_assoc]
      refine le_trans (add_le_add le_rfl ?_) ih
      have h1 : (0:ℝ) ≤ polyCost ((N:ℝ)+1+1) := by unfold polyCost; positivity
      unfold cost
      push_cast
      rw [pow_succ (p:ℝ) (N+1)]
      calc
        _ ≤ 4*((N:ℝ)+1+1)^3/(p:ℝ)^(N+1) +
            polyCost ((N:ℝ)+1+1)/((p:ℝ)^(N+1)*2) := by gcongr
        _ = _ := by unfold polyCost; field_simp; ring
  exact le_trans (le_add_of_nonneg_right (by unfold polyCost; positivity)) h

private theorem log_decomp (ha : 0 < a) (hau : a ≤ A) (hs : Smooth Y a) :
    lg a = ∑ p ∈ Y.primesLE, ∑ j ∈ Ioc 0 A, if p^j ∣ a then lg p else 0 := by
  have h1 : lg a = ∑ p ∈ a.primeFactors, (a.factorization p:ℝ)*lg p := by
    have he := congrArg lg (Nat.prod_primeFactors_pow_factorization ha.ne')
    refine he.trans ?_
    have hp (q : ℕ) (hq : q ∈ a.primeFactors) : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    unfold lg
    rw [Nat.cast_prod, Real.log_prod (fun q hq => by
      have := hp q hq
      positivity)]
    simp only [Nat.cast_pow,Real.log_pow]
  have sub : a.primeFactors ⊆ Y.primesLE := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨hs p h1 h2,h1⟩
  rw [h1,sum_subset sub (fun p _ hn => by
    have h0 : a.factorization p = 0 := by
      by_contra! hh
      exact hn (by simpa using (Finsupp.mem_support_iff.mpr hh : p ∈ a.factorization.support))
    rw [h0,Nat.cast_zero,zero_mul])]
  apply sum_congr rfl
  intro p hp
  have h2 := primesLE Y p hp
  have he : ((Ioc 0 A).filter fun j => p^j ∣ a) = Ioc 0 (a.factorization p) := by
    ext i
    have := Nat.factorization_lt p ha.ne'
    rw [mem_filter,mem_Ioc,mem_Ioc,h2.pow_dvd_iff_le_factorization ha.ne']
    omega
  rw [← sum_filter,he,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]

private theorem point_cost (g : RangeOK lo k A Z r) (hp : p.Prime) (hb : 0 < b)
    (hh : b*p^j ≤ A) :
    wt lo k (b*p^j)*(lg (b*p^j))^2 ≤
    cost p j*(wt lo k b*((lg b)^2+(lg p)^2)) := by
  have he := wt_mul g hb (Nat.pow_pos hp.pos) hh
  rw [Nat.divisors_prime_pow hp,card_map,card_range,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at he
  have h0 := wt_nn lo k b
  have h1 : (lg (b*p^j))^2 ≤ 2*((j:ℝ)+1)^2*((lg b)^2+(lg p)^2) := by
    rw [lg_mul hb (Nat.pow_pos hp.pos),lg_pow]
    have hj : (0:ℝ) ≤ j := by positivity
    have ht : (1:ℝ) ≤ (j+1:ℝ)^2 := by nlinarith
    have hu : (j:ℝ)^2 ≤ (j+1:ℝ)^2 := by nlinarith
    nlinarith only [sq_nonneg (lg b-(j:ℝ)*lg p),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (lg b)),mul_le_mul_of_nonneg_right hu (sq_nonneg (lg p))]
  exact (mul_le_mul he h1 (sq_nonneg _) (by positivity)).trans
    (le_of_eq (by unfold cost; ring))


def mass0 (lo k A Y : ℕ) := ∑ a ∈ small A Y, wt lo k a
def mass2 (lo k A Y : ℕ) := ∑ a ∈ small A Y, wt lo k a * (lg a)^2
def mass3 (lo k A Y : ℕ) := ∑ a ∈ small A Y, wt lo k a * (lg a)^3

theorem mass0_nn (lo k A Y : ℕ) : 0 ≤ mass0 lo k A Y :=
  sum_nonneg fun _ _ => wt_nn _ _ _

private theorem cost_group (g : RangeOK lo k A Z r)
    (hp : p ∈ Y.primesLE) (j : ℕ) :
    (∑ a ∈ small A Y, if p^j ∣ a then lg p * (wt lo k a * (lg a)^2) else 0) ≤
    (lg p * cost p j) * (mass2 lo k A Y + (lg Y)^2 * mass0 lo k A Y) := by
  obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp hp
  have hp0 := Nat.pow_pos hp.pos (n:=j)
  have hn := lg_nn p
  have hc : 0 ≤ cost p j := by unfold cost; positivity
  unfold mass2 mass0
  rw [← sum_filter,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum_of_injOn (· / p^j)
  · intro m hm n hn he
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hm).2, Nat.mul_div_cancel' (mem_filter.mp hn).2]
      using congrArg (p^j * ·) he
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨hh,hd⟩ := mem_filter.mp ha
    obtain ⟨he,hs⟩ := mem_filter.mp hh
    obtain ⟨h1,h2⟩ := mem_Ioc.mp he
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) hp0,
      (Nat.div_le_self _ _).trans h2⟩, fun q hq hh =>
      hs q hq (dvd_trans hh (Nat.div_dvd_of_dvd hd))⟩
  · intro m hm
    obtain ⟨hx,hd⟩ := mem_filter.mp hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    have hh := point_cost (j:=j) g hp (Nat.div_pos (Nat.le_of_dvd h1 hd) hp0)
      (by rwa [Nat.div_mul_cancel hd])
    rw [Nat.div_mul_cancel hd] at hh
    apply (mul_le_mul_of_nonneg_left hh hn).trans
    rw [← mul_assoc,mul_add,mul_comm _ ((lg p)^2)]
    have hl := lg_nn p
    have hy := lg_mono hp.pos hpy
    have := wt_nn lo k (m/p^j)
    gcongr
  · intro b _ _
    have := wt_nn lo k b
    positivity

theorem third_step (g : RangeOK lo k A Z r) (Y : ℕ) :
    mass3 lo k A Y ≤ 816*lg Y*(mass2 lo k A Y+(lg Y)^2 * mass0 lo k A Y) := by
  let D := mass2 lo k A Y+(lg Y)^2 * mass0 lo k A Y
  have hn : 0 ≤ D := add_nonneg (sum_nonneg fun _ _ => mul_nonneg (wt_nn _ _ _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (mass0_nn _ _ _ _))
  let F := fun a p j => if p^j ∣ a then lg p*(wt lo k a*(lg a)^2) else 0
  have terms (a : ℕ) (ha : a ∈ small A Y) :
      wt lo k a*(lg a)^3 = ∑ p ∈ Y.primesLE, ∑ j ∈ Ioc 0 A, F a p j := by
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    have he := log_decomp (mem_Ioc.mp h1).1 (mem_Ioc.mp h1).2 h2
    calc
      _ = lg a * (wt lo k a * (lg a)^2) := by ring
      _ = _ := by
        conv_lhs => lhs; rw [he]
        simp only [sum_mul,ite_mul,zero_mul,F]
  calc
    _ = ∑ p ∈ Y.primesLE, ∑ a ∈ small A Y, ∑ j ∈ Ioc 0 A, F a p j :=
      (sum_congr rfl terms).trans sum_comm
    _ ≤ ∑ p ∈ Y.primesLE, 408*(lg p/p)*D := by
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      apply le_trans (sum_le_sum (fun j _ => cost_group g hp j))
      rw [← sum_mul,← mul_sum]
      have he := cost_sum (primesLE Y p hp) A
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (lg_nn p)) hn).trans
        (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (by linarith only [log_prime_sum Y]) hn


private theorem young (x y : ℝ) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    1632*y*x^2 ≤ x^3 + 1632^3*y^3 := by
  rcases le_total (1632*y) x with h|h
  · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),show 0 ≤ y^3 by positivity]
  · nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) hy,
      show 0 ≤ x^3 by positivity]

theorem third_moment (g : RangeOK lo k A Z r) (Y : ℕ) :
    mass3 lo k A Y ≤ 5000000000*(lg Y)^3*mass0 lo k A Y := by
  have h1 : 1632*lg Y*mass2 lo k A Y ≤
      mass3 lo k A Y + 1632^3*(lg Y)^3*mass0 lo k A Y := by
    unfold mass2 mass3 mass0
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (young (lg i) (lg Y) (lg_nn Y) (lg_nn i)) (wt_nn lo k i)]
  have h0 := mul_nonneg (pow_nonneg (lg_nn Y) 3) (mass0_nn lo k A Y)
  linarith only [h1,h0,third_step g Y]

theorem small_mono {Y Z : ℕ} (hy : Y ≤ Z) : small A Y ⊆ small A Z := by
  intro m h
  obtain ⟨hh,hs⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hh,fun p hp hd => (hs p hp hd).trans hy⟩

theorem mass0_mono {Y Z : ℕ} (hy : Y ≤ Z) :
    mass0 lo k A Y ≤ mass0 lo k A Z :=
  sum_le_sum_of_subset_of_nonneg (small_mono hy) (fun _ _ _ => wt_nn _ _ _)

def tail (lo k A Y Z : ℕ) :=
  ∑ a ∈ small A Y, if A < a*Z then wt lo k a else 0

theorem tail_bound (g : RangeOK lo k A Z r) (hy : Y ≤ Z) :
    tail lo k A Y Z * (lg Z)^3 ≤ 5000000000*(lg Y)^3*mass0 lo k A Z := by
  have h : 0 ≤ lg Y := lg_nn _
  refine le_trans ?_ ((third_moment g Y).trans
    (mul_le_mul_of_nonneg_left (mass0_mono hy) (by positivity)))
  unfold tail mass3
  rw [sum_mul]
  apply sum_le_sum
  intro a ha
  split
  next hcut =>
    have hp : Z ≤ a := by
      by_contra! he
      have h2 := (Nat.pow_le_pow_right g.zp (show 2 ≤ 200 by decide)).trans g.az
      nlinarith only [Nat.mul_le_mul_right Z he.le,h2,hcut]
    have hl := lg_mono g.zp hp
    have hn := lg_nn Z
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hl _) (wt_nn _ _ _)
  next =>
    rw [zero_mul]
    exact mul_nonneg (wt_nn _ _ _) (pow_nonneg (lg_nn _) _)

end
end Window.Middle
