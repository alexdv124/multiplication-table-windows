import Window.Middle.Harmonic

namespace Window.Middle
open Finset
noncomputable section

def correction (a d e t i : ℕ) : ℝ :=
  if d ∣ i then saw ((t:ℝ)/((a:ℝ)*i*e)) else 0

theorem end_sum {a d e t k r h : ℕ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hk : 8*r^23 ≤ k) (hs : a*d*e ≤ r) (hh : k ≤ h)
    (ht : (t=0 ∧ r*k ≤ h) ∨ k^2 ≤ t) (hu : t ≤ 2*k^2)
    (x y : ℕ) (hy : y ≤ k) :
    (r:ℝ)*|∑ i ∈ Ioc x y, correction a d e t i| ≤ 27*h := by
  simp only [correction]
  rw [sum_multiple _ _ _ _ hd]
  let T := (t:ℝ) / ((a:ℝ)*d*e)
  have eq (i : ℕ) : (t:ℝ)/((a:ℝ)*↑(i*d)*e) = val T i := by
    dsimp [val,T]
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [eq]
  have hy' := (Nat.div_le_self y d).trans hy
  rcases ht with h1|ht
  · have hb : |∑ i ∈ Ioc (x/d) (y/d), saw (val T i)| ≤ (k:ℝ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => saw_le _)).trans
      rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      exact_mod_cast (Nat.sub_le _ _).trans hy'
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r)).trans (by
      exact_mod_cast (show r*k ≤ 27*h by omega))
  · have hpos : 0 < (a:ℝ)*d*e := by positivity
    have hden : (a:ℝ)*d*e ≤ r := by exact_mod_cast hs
    have hlo : (k:ℝ)^2 ≤ T*r := by
      dsimp [T]
      rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
      exact mul_le_mul (by exact_mod_cast ht) hden hpos.le (by positivity)
    have hhi : T ≤ 2*(k:ℝ)^2 :=
      (div_le_self (Nat.cast_nonneg _) (by
        exact_mod_cast (show 1 ≤ a*d*e by exact Nat.mul_pos (Nat.mul_pos ha hd) he))).trans
        (by exact_mod_cast hu)
    exact (saw_bound hr hk hlo hhi hy').trans (by gcongr)

theorem end_weight {a d e t k r h lo : ℕ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hk : 8*r^23 ≤ k) (hs : a*d*e ≤ r) (hh : k ≤ h)
    (ht : (t=0 ∧ r*k ≤ h) ∨ k^2 ≤ t) (hu : t ≤ 2*k^2) :
    |∑ i ∈ support lo k a.divisors, correction a d e t i| ≤
      a.divisors.card * (27*(h:ℝ)/r) := by
  apply sum_support
  intro s _ x _
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact end_sum ha hd he hr hk hs hh ht hu x _ (Nat.div_le_self k s)

def pairTerm (a d e x h i : ℕ) : ℝ :=
  if d ∣ i then (((x+h)/(a*i*e):ℕ):ℝ) - ((x/(a*i*e):ℕ):ℝ) else 0

private theorem floor_formula (t n : ℕ) :
    2*((t/n:ℕ):ℝ) = 2*((t:ℝ)/n) - 1 + saw ((t:ℝ)/n) := by
  rw [saw,← Int.self_sub_floor,Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_ediv,
    Int.cast_natCast]
  ring

theorem centered (a d e x h i : ℕ) (hd : 0 < d) :
    pairTerm a d e x h i -
      (h:ℝ)/(a*d*e) * (if d ∣ i then (d:ℝ)/i else 0) =
      (correction a d e (x+h) i - correction a d e x i)/2 := by
  by_cases hh : d ∣ i
  · simp only [pairTerm,correction,ite_eq_left hh]
    have hi : (h:ℝ)/((a:ℝ)*d*e)*(d/i) = (h:ℝ)/((a:ℝ)*i*e) := by
      by_cases hn : a*i*e = 0
      · rcases Nat.mul_eq_zero.mp hn with h|h
        · rcases Nat.mul_eq_zero.mp h with h|h <;> simp [h]
        · simp [h]
      have hp : 0 < a*i*e := Nat.pos_of_ne_zero hn
      have ha := Nat.pos_of_ne_zero (show a ≠ 0 by rintro rfl; simp at hn)
      have he := Nat.pos_of_ne_zero (show e ≠ 0 by rintro rfl; simp at hn)
      have hi := Nat.pos_of_ne_zero (show i ≠ 0 by rintro rfl; simp at hn)
      field_simp
    rw [hi]
    have h1 := floor_formula (x+h) (a*i*e)
    have h2 := floor_formula x (a*i*e)
    push_cast at h1 h2
    rw [add_div] at h1
    rw [Nat.cast_add,add_div]
    linarith only [h1,h2]
  · simp [pairTerm,correction,hh]


def lattice (lo k a d e x h : ℕ) :=
  ∑ i ∈ support lo k a.divisors, pairTerm a d e x h i

def main (lo k a h : ℕ) := (h:ℝ)/a * harmonic lo k a
def remainder (a h r : ℕ) := 28*(h:ℝ)*a.divisors.card/r

def WindowRange (k r x h : ℕ) : Prop :=
  k ≤ h ∧ k^2 ≤ x+h ∧ x+h ≤ 2*k^2 ∧ ((x=0 ∧ r*k ≤ h) ∨ k^2 ≤ x)

/-- A finite, power-saving form of the pair estimate, with a common discrete
    harmonic main term for all divisibility conditions and both windows. -/
theorem lattice_estimate {lo k a d e x h r : ℕ} (ha : 0 < a) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hk : 8*r^23 ≤ k) (hs : a*d*e ≤ r) (hl : r*d*a ≤ lo)
    (hj : WindowRange k r x h) :
    |lattice lo k a d e x h - main lo k a h / ((d:ℝ)*e)| ≤ remainder a h r := by
  let c := (h:ℝ)/((a:ℝ)*d*e)
  let H := ∑ i ∈ support lo k a.divisors, if d ∣ i then (d:ℝ)/i else 0
  let F (t : ℕ) := ∑ i ∈ support lo k a.divisors, correction a d e t i
  have e1 : lattice lo k a d e x h - c*H = (F (x+h)-F x)/2 := by
    unfold lattice H c F
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    conv_rhs => rw [div_eq_mul_inv,sum_mul]
    simp only [← div_eq_mul_inv]
    exact sum_congr rfl (fun i _ => centered _ _ _ _ _ _ hd)
  have e2 : main lo k a h / ((d:ℝ)*e) = c*harmonic lo k a := by
    simp only [main,c,div_eq_mul_inv,mul_inv_rev]; ring
  have h1 : |F (x+h)| ≤ _ :=
    end_weight (lo:=lo) ha hd he hr hk hs hj.1 (.inr hj.2.1) hj.2.2.1
  have h2 : |F x| ≤ _ :=
    end_weight (lo:=lo) ha hd he hr hk hs hj.1 hj.2.2.2
      ((Nat.le_add_right x h).trans hj.2.2.1)
  have h3 : c ≤ h := div_le_self (by positivity) (by
    exact_mod_cast (show 1 ≤ a*d*e from Nat.mul_pos (Nat.mul_pos ha hd) he))
  have h4 : |c*(H-harmonic lo k a)| ≤ (h:ℝ)*(a.divisors.card*(1/(r:ℝ))) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ c by dsimp [c]; positivity)]
    exact mul_le_mul h3 (harmonic_shift hd hr hl) (abs_nonneg _) (by positivity)
  rw [e2,show lattice lo k a d e x h - c*harmonic lo k a =
    (lattice lo k a d e x h - c*H) + c*(H-harmonic lo k a) by ring, e1]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h5 := (abs_sub (F (x+h)) (F x)).trans (add_le_add h1 h2)
  apply (add_le_add (div_le_div_of_nonneg_right h5 (by norm_num : (0:ℝ) ≤ 2)) h4).trans
  unfold remainder
  exact le_of_eq (by ring)

end
end Window.Middle
