import Window.Middle.Slope

namespace Window.Middle
open Finset
noncomputable section

open scoped Classical

def strip (k r q : ℕ) (p : ℤ) (T : ℝ) :=
  (Ioc 0 k).filter fun i => |(q:ℝ)*slope T i-p| < 1/(r:ℝ)^8

private theorem strip_diam {k r q i j : ℕ} {p : ℤ} {T : ℝ}
    (hr : 1 ≤ r) (ht : (k:ℝ)^2 ≤ T*r) (hq : 0 < q)
    (hi : i ∈ strip k r q p T) (hj : j ∈ strip k r q p T) (hij : i ≤ j) :
    (j-i)*r^7 ≤ 2*k := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  obtain ⟨h3,h4⟩ := mem_filter.mp hj
  obtain ⟨hi0,hik⟩ := mem_Ioc.mp h1
  have hjk := (mem_Ioc.mp h3).2
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hk0 : (0:ℝ) < k := by exact_mod_cast hi0.trans_le hik
  have h5 : (j:ℝ)-i ≤ (r:ℝ)*k*(slope T i - slope T j) :=
    slope_lower hr0 hk0 ht (by exact_mod_cast hi0) (by exact_mod_cast hij) (by exact_mod_cast hjk)
  have h6 : slope T i - slope T j ≤ 2/(r:ℝ)^8 := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<q by linarith)
    have hq2 := le_mul_of_one_le_left (show 0 ≤ 2/(r:ℝ)^8 by positivity) hq1
    exact le_trans (by rw [show (2:ℝ)/r^8 = 1/(r:ℝ)^8+1/r^8 by ring]; linarith only [(abs_lt.mp h2).2,(abs_lt.mp h4).1]) hq2
  have hh : ((j:ℝ)-i)*r^7 ≤ 2*k := by
    calc
      _ ≤ (r:ℝ)*k*(2/r^8)*r^7 :=
        mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (by positivity)
      _ = _ := by field_simp
  rw [← Nat.cast_sub hij] at hh
  exact_mod_cast hh

private theorem strip_card {k r q : ℕ} (p : ℤ) {T : ℝ}
    (hr : 1 ≤ r) (ht : (k:ℝ)^2 ≤ T*r) (hq : 0 < q) :
    (strip k r q p T).card ≤ 2*k/r^7 + 1 := by
  let S := strip k r q p T
  rcases S.eq_empty_or_nonempty with e|h
  · change S.card ≤ _
    rw [e,card_empty]; exact Nat.zero_le _
  have sub : S ⊆ Icc (S.min' h) (S.min' h + 2*k/r^7) := by
    intro j hj
    have hl := S.min'_le j hj
    have hu := strip_diam hr ht hq (S.min'_mem h) hj hl
    have he := (Nat.le_div_iff_mul_le (by positivity : 0 < r^7)).mpr hu
    exact mem_Icc.mpr ⟨hl,by omega⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Icc,add_assoc,Nat.add_sub_cancel_left])

def badStarts (k r : ℕ) (T : ℝ) := (Ioc 0 k).filter
  (fun i => i*r < k ∨ resonance r T i)

private theorem numerator {i k q r : ℕ} {T : ℝ} {p : ℤ}
    (hr : 1 ≤ r) (hk : 0 < k) (hx : k ≤ i*r) (hT : 0 ≤ T)
    (ht : T ≤ 2*(k:ℝ)^2) (hqu : q ≤ r)
    (hp : |(q:ℝ)*slope T i-p| < 1/(r:ℝ)^8) :
    p ∈ Icc (-1:ℤ) (2*(r:ℤ)^3+1) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hi : (k:ℝ)/r ≤ i := (div_le_iff₀ hr0).mpr (by exact_mod_cast hx)
  have hub : (q:ℝ)*slope T i ≤ 2*(r:ℝ)^3 := by
    unfold slope
    calc
      _ ≤ (r:ℝ)*(2*k^2/((k:ℝ)/r)^2) := by gcongr
      _ = _ := by field_simp
  have h0 : 0 ≤ (q:ℝ)*slope T i := by unfold slope; positivity
  have hp' := abs_lt.mp (hp.trans_le
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by exact_mod_cast hr : (1:ℝ) ≤ r) (n:=8))))
  rw [mem_Icc]
  exact_mod_cast (show (-1:ℝ) ≤ p ∧ (p:ℝ) ≤ 2*(r:ℝ)^3 + 1 by constructor <;> linarith)

theorem few_bad {k r : ℕ} {T : ℝ} (hr : 1 ≤ r) (hk : r^7 ≤ k)
    (ht : (k:ℝ)^2 ≤ T*r) (hu : T ≤ 2*(k:ℝ)^2) :
    r*(badStarts k r T).card ≤ 16*k := by
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hT : 0 ≤ T := nonneg_of_mul_nonneg_left (by linarith [sq_nonneg (k:ℝ)] : 0 ≤ T*r)
    (by positivity)
  let P := Icc (-1:ℤ) (2*(r:ℤ)^3+1)
  let B (q : ℕ) := P.biUnion (fun p => strip k r q p T)
  have sub : badStarts k r T ⊆ Ioc 0 (k/r) ∪ (Ioc 0 r).biUnion B := by
    intro i hi
    obtain ⟨hh,hi'⟩ := mem_filter.mp hi
    rw [mem_union]
    by_cases h : i*r < k
    · exact .inl (mem_Ioc.mpr ⟨(mem_Ioc.mp hh).1,(Nat.le_div_iff_mul_le hr).mpr h.le⟩)
    obtain ⟨q,hq,hqu,p,hp⟩ := hi'.resolve_left h
    exact .inr (mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hq,hqu⟩,
      mem_biUnion.mpr ⟨p,numerator hr hk0 (le_of_not_gt h) hT hu hqu hp,mem_filter.mpr ⟨hh,hp⟩⟩⟩)
  have hpc : P.card ≤ 5*r^3 := by
    dsimp [P]
    rw [Int.card_Icc]
    have he : (1:ℤ) ≤ (r:ℤ)^3 := by exact_mod_cast Nat.one_le_pow 3 r hr
    rw [← Nat.cast_pow]
    have hpow := Nat.one_le_pow 3 r hr
    omega
  have hb : ((Ioc 0 r).biUnion B).card ≤ r * (5*r^3*(2*k/r^7+1)) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _q ∈ Ioc 0 r, 5*r^3*(2*k/r^7+1) := by
        apply sum_le_sum
        intro q hq
        refine card_biUnion_le.trans ?_
        exact (sum_le_sum (s:=P) (fun p _ => strip_card p hr ht (mem_Ioc.mp hq).1)).trans
          (by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; gcongr)
      _ = _ := by simp
  have hf : r^7*(2*k/r^7+1) ≤ 3*k := by
    rw [mul_add,mul_one]
    exact le_trans (Nat.add_le_add (Nat.mul_div_le _ _) hk) (by omega)
  have he : r*(r*(5*r^3*(2*k/r^7+1))) ≤ 15*k := by
    calc
      _ = 5*(r^5*(2*k/r^7+1)) := by ring
      _ ≤ 5*(r^7*(2*k/r^7+1)) := by gcongr; omega
      _ ≤ _ := by omega
  have hi := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hb))
  rw [Nat.card_Ioc,Nat.sub_zero] at hi
  apply le_trans (Nat.mul_le_mul_left r hi)
  rw [mul_add]
  exact le_trans (Nat.add_le_add (Nat.mul_div_le k r) he) (by omega)

end
end Window.Middle
