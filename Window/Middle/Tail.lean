import Window.Middle.Moment

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical
variable {lo k A Z r a p n : ℕ}

def cut (A Z a : ℕ) := (forbidden A Z a).sup id

theorem cut_le (A Z a : ℕ) : cut A Z a ≤ Z :=
  Finset.sup_le fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).1

theorem forbidden_eq (A Z a : ℕ) : forbidden A Z a = (cut A Z a).primesLE := by
  ext p
  constructor
  · intro h
    exact Nat.mem_primesLE.mpr ⟨le_sup (f:=id) h, (Nat.mem_primesLE.mp (mem_filter.mp h).1).2⟩
  intro h
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans (cut_le A Z a),hp⟩,?_⟩
  by_contra! hn
  have hu : cut A Z a ≤ p-1 := by
    apply Finset.sup_le
    intro q hq
    have he := (mem_filter.mp hq).2
    obtain ⟨t,ht,hd,hlt⟩ := he.resolve_left (not_le.mpr hn.1)
    have hh := hn.2 t ht hd
    change q ≤ p-1
    omega
  have := hp.pos
  omega

theorem skipped (hp : p ∈ Z.primesLE) (hc : cut A Z a < p) :
    A < a*Z ∧ Smooth p a := by
  have h : p ∉ forbidden A Z a := fun h => not_le.mpr hc (le_sup (f:=id) h)
  refine ⟨lt_of_not_ge (fun hn => h (mem_filter.mpr ⟨hp,.inl hn⟩)),?_⟩
  intro q hq hd
  exact le_of_not_gt (fun hl => h (mem_filter.mpr ⟨hp,.inr ⟨q,hq,hd,hl⟩⟩))

def V (n : ℕ) := 1 / U n.primesLE ^ 2
def step (p : ℕ) := 2/((p:ℝ)*(lg p)^2)
theorem step_nn (p : ℕ) : 0 ≤ step p := by unfold step; positivity

theorem V_step (hp : Nat.Prime (n+1)) : V n ≤ V (n+1) + step (n+1) := by
  have hnp : n+1 ∉ n.primesLE := fun h => (Nat.not_succ_le_self n) (Nat.mem_primesLE.mp h).1
  have hu := U_lower (z:=n) (by have := hp.two_le; omega)
  have h0 := lg_pos hp.one_lt
  have hup : 0 < U n.primesLE := h0.trans_le hu
  have hn : (1:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast hp.one_lt
  have hn' : (0:ℝ) < ((n+1:ℕ):ℝ)-1 := by linarith
  unfold V step
  rw [Nat.primesLE_succ,ite_eq_left hp,U_insert hnp]
  have he : 2/(((n+1:ℕ):ℝ)*U n.primesLE^2) ≤ 2/(((n+1:ℕ):ℝ)*lg (n+1)^2) := by gcongr
  refine le_trans ?_ (add_le_add le_rfl he)
  field_simp
  nlinarith

def extra (A Z a p : ℕ) := if A < a*Z ∧ Smooth p a then step p else 0

theorem cut_compare (A Z a : ℕ) :
    V (cut A Z a) ≤ V Z + ∑ p ∈ Z.primesLE, extra A Z a p := by
  have aux (n : ℕ) (hl : cut A Z a ≤ n) (hn : n ≤ Z) :
      V (cut A Z a) ≤ V n + ∑ p ∈ n.primesLE, extra A Z a p := by
    induction n, hl using Nat.le_induction with
    | base =>
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => by
        unfold extra; split; exact step_nn _; exact le_rfl)
    | succ n hl ih =>
      apply le_trans (ih (by omega))
      by_cases h : Nat.Prime (n+1)
      · have hs := skipped (a:=a) (A:=A) (Nat.mem_primesLE.mpr ⟨hn,h⟩) (Nat.lt_succ_of_le hl)
        have hnp : n+1 ∉ n.primesLE := fun hh => (Nat.not_succ_le_self n) (Nat.mem_primesLE.mp hh).1
        rw [Nat.primesLE_succ,ite_eq_left h,sum_insert hnp,
          show extra A Z a (n+1) = step (n+1) from ite_eq_left hs]
        linarith only [V_step h]
      · simp only [V,Nat.primesLE_succ,ite_eq_right h,le_refl]
  exact aux _ (cut_le A Z a) le_rfl


private theorem group_extra (lo k A Z : ℕ) (hp : p ≤ Z) :
    ∑ a ∈ small A Z, wt lo k a * extra A Z a p =
      step p * tail lo k A p Z := by
  have he : (small A Z).filter (fun a => Smooth p a) = small A p := by
    ext a
    exact mem_filter.trans (show a ∈ small A Z ∧ Smooth p a ↔ a ∈ small A p from
      ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h.1).1,h.2⟩,
       fun h => ⟨small_mono hp h,(mem_filter.mp h).2⟩⟩)
  unfold tail
  rw [← he,mul_sum,sum_filter]
  apply sum_congr rfl
  intro i _
  unfold extra
  by_cases h : Smooth p i <;> simp [h,mul_comm]

private theorem extra_bound (g : RangeOK lo k A Z r) (hp : p ∈ Z.primesLE) :
    (∑ a ∈ small A Z, wt lo k a * extra A Z a p) * lg Z ^ 3 ≤
       10000000000 * (lg p/p) * mass0 lo k A Z := by
  obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
  have hp0 := h2.pos
  have hp1 := lg_pos h2.one_lt
  rw [group_extra lo k A Z h1,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (tail_bound g h1) (step_nn p)).trans ?_
  unfold step
  exact le_of_eq (by field_simp; ring)

def density0 (lo k A Z : ℕ) := V Z * mass0 lo k A Z

theorem tail_compare (g : RangeOK lo k A Z r) :
    ∑ a ∈ small A Z, wt lo k a * V (cut A Z a) ≤
      8000000000001*density0 lo k A Z := by
  let S := mass0 lo k A Z
  let E := ∑ p ∈ Z.primesLE, ∑ a ∈ small A Z, wt lo k a * extra A Z a p
  have hs : 0 ≤ S := mass0_nn _ _ _ _
  have hz := lg_pos g.z
  have he : E * lg Z ^ 3 ≤ 20000000000*lg Z*S := by
    unfold E
    rw [sum_mul]
    apply (sum_le_sum (fun p hp => extra_bound g hp)).trans
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (by linarith only [log_prime_sum Z]) hs
  have hc : 1 ≤ 400*lg Z^2*V Z := by
    have hp : 0 < U Z.primesLE := lt_of_lt_of_le (by norm_num) (U_ge (primesLE Z))
    have h1 := pow_le_pow_left₀ hp.le (U_upper g.z) 2
    unfold V
    field_simp
    linarith only [h1]
  have h3 : E ≤ 8000000000000*density0 lo k A Z := by
    apply le_of_mul_le_mul_right _ (show 0 < lg Z^3 by positivity)
    have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ lg Z * S by positivity)
    change _ ≤ 8000000000000*(V Z*S)*lg Z^3
    linarith only [h1,he]
  calc
    _ ≤ ∑ a ∈ small A Z, wt lo k a * (V Z + ∑ p ∈ Z.primesLE, extra A Z a p) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (cut_compare _ _ _) (wt_nn _ _ _)
    _ = density0 lo k A Z + E := by
      simp only [mul_add,sum_add_distrib,← sum_mul,density0,mass0,E]
      rw [mul_comm (V Z),sum_comm (s:=Z.primesLE)]
      simp only [mul_sum]
    _ ≤ _ := by linarith only [h3]

end
end Window.Middle
