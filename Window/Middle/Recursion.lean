import Window.Middle.Budget

namespace Window.Middle
open Finset
noncomputable section


def scaled (D : Data) (z d e : ℕ) := ((d:ℝ)*e)*box D z.primesLE d e

def initial (D : Data) (M L : ℝ) : Prop :=
  ∀ d e : ℕ, 0 < d → 0 < e → lg (d*e) < L →
    |scaled D 0 d e - M| ≤ err M 1 (L-lg (d*e))

theorem scaled_step (D : Data) {n d e : ℕ} (hp : (n+1).Prime)
    (hd : ¬(n+1) ∣ d) (he : ¬(n+1) ∣ e) :
    scaled D (n+1) d e = scaled D n d e -
      scaled D n ((n+1)*d) e / ((n+1:ℕ):ℝ) -
      scaled D n d ((n+1)*e) / ((n+1:ℕ):ℝ) +
      scaled D n ((n+1)*d) ((n+1)*e) / ((n+1:ℕ):ℝ)^2 := by
  simp only [scaled,Nat.primesLE_succ,ite_eq_left hp,box_step _ _ hp hd he,Nat.cast_mul]
  have hp0 : (0:ℝ) < (↑(n+1:ℕ):ℝ) := by positivity
  field_simp

theorem free_left {n d e : ℕ} (h : free (n+1).primesLE (d*e)) :
    free n.primesLE (d*e) := fun q hq => h q (Nat.primesLE_mono (by omega : n ≤ n+1) hq)

theorem free_upgrade {n d : ℕ} (hp : (n+1).Prime) (h : free n.primesLE d) :
    free n.primesLE ((n+1)*d) := by
  intro q hq hd
  obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hq
  rcases h2.dvd_mul.mp hd with e|e
  · have := (Nat.prime_dvd_prime_iff_eq h2 hp).mp e
    omega
  · exact h _ hq e

/-- A direct two-variable sieve by induction on the largest prime.
    Children use at most two further factors of p. -/
theorem recursion {D : Data} {M L : ℝ} (hm : 0 ≤ M) (h0 : initial D M L) (n : ℕ)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hl : lg (d*e) < L)
    (hf : free n.primesLE (d*e)) :
    |scaled D n d e - M / (U n.primesLE)^2| ≤ err M (U n.primesLE) (L-lg (d*e)) := by
  induction n generalizing d e with
  | zero => simpa [U] using h0 d e hd he hl
  | succ n ih =>
    have hfree := free_left hf
    have prev := ih hd he hl hfree
    by_cases hp : Nat.Prime (n+1)
    · have hu : 0 < U n.primesLE := lt_of_lt_of_le (by norm_num) (U_ge (primesLE n))
      have hnp : n+1 ∉ n.primesLE := fun h => (Nat.not_succ_le_self n) (Nat.mem_primesLE.mp h).1
      have hp2 : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hp.two_le
      have hpe := hf (n+1) (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩)
      let R := L-lg (d*e)
      have hr : 0 < R := sub_pos.mpr hl
      rw [Nat.primesLE_succ,ite_eq_left hp,U_insert hnp]
      by_cases cut : R ≤ 20*lg (n+1)
      · have hc : R ≤ 20*U n.primesLE :=
          cut.trans (mul_le_mul_of_nonneg_left (U_lower (by have := hp.two_le; omega)) (by norm_num))
        apply stopped hm hp2 hu hr hc prev
        · exact mul_nonneg (by positivity) (box_nn _ _ _ _)
        · exact mul_le_mul_of_nonneg_left (box_mono _ _ _
            (Nat.primesLE_mono (Nat.le_succ n))) (by positivity)
      have hchild (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : free n.primesLE (a*b))
          (hle : lg (a*b) ≤ lg (d*e)+2*lg (n+1)) :
          |scaled D n a b - M / (U n.primesLE)^2| ≤ 12/5*err M (U n.primesLE) R := by
        have hb' : 9*R ≤ 10*(L-lg (a*b)) := by dsimp [R] at *; linarith
        exact (ih ha hb (by linarith [show 0 < R from hr]) hg).trans (err_child hm hr hb')
      rw [scaled_step D hp (fun h => hpe (dvd_mul_of_dvd_left h _))
        (fun h => hpe (dvd_mul_of_dvd_right h _))]
      apply expanded hm hp2 hu prev
      · apply hchild _ _ (Nat.mul_pos hp.pos hd) he
        · rw [mul_assoc]; exact free_upgrade hp hfree
        · rw [mul_assoc,lg_mul hp.pos (Nat.mul_pos hd he)]; linarith [lg_nn (n+1)]
      · apply hchild _ _ hd (Nat.mul_pos hp.pos he)
        · rw [mul_left_comm d]; exact free_upgrade hp hfree
        · rw [mul_left_comm d,lg_mul hp.pos (Nat.mul_pos hd he)]; linarith [lg_nn (n+1)]
      · apply hchild _ _ (Nat.mul_pos hp.pos hd) (Nat.mul_pos hp.pos he)
        · rw [mul_assoc,mul_left_comm d]; exact free_upgrade hp (free_upgrade hp hfree)
        · rw [mul_assoc,mul_left_comm d,lg_mul hp.pos (Nat.mul_pos hp.pos (Nat.mul_pos hd he)),
            lg_mul hp.pos (Nat.mul_pos hd he)]; linarith
    · simpa only [scaled,Nat.primesLE_succ,ite_eq_right hp] using prev


theorem at_root {D : Data} {M L : ℝ} (hm : 0 ≤ M) (h0 : initial D M L) (n : ℕ)
    (hL : 30*U n.primesLE ≤ L) :
    M/(U n.primesLE)^2 / 2 ≤ box D n.primesLE 1 1 ∧
      box D n.primesLE 1 1 ≤ 2*(M/(U n.primesLE)^2) := by
  let u := U n.primesLE
  have hu : 0 < u := lt_of_lt_of_le (by norm_num) (U_ge (primesLE n))
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hh : |box D n.primesLE 1 1 - M/u^2| ≤ err M u L := by
    have hfree : free n.primesLE (1*1) := fun p hp hd =>
      (primesLE n p hp).ne_one (Nat.eq_one_of_dvd_one hd)
    simpa [scaled,lg,u] using recursion hm h0 n (d:=1) (e:=1) (by decide) (by decide)
      (by simpa [lg] using hl) hfree
  have he : err M u L ≤ M/u^2/2 := by
    have hz : 20/L*u ≤ 2/3 := by field_simp; change 30*u ≤ L at hL; linarith
    have hp := pow_le_pow_left₀ (by positivity) hz 8
    have hc : err M u L * u^2 ≤ M*(1/2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (show (2/3:ℝ)^8 ≤ 1/2 by norm_num) hm)
      have ha := mul_le_mul_of_nonneg_left hp hm
      rw [mul_pow] at ha
      unfold err; linarith only [ha]
    rw [show M/u^2/2 = M*(1/2)/u^2 by ring]
    exact (le_div_iff₀ (by positivity)).mpr hc
  have hn : 0 ≤ M / u^2 := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp (hh.trans he)
  change M/u^2/2 ≤ _ ∧ _ ≤ 2*(M/u^2)
  constructor <;> linarith only [h1,h2,hn]

theorem root_range {D : Data} {M : ℝ} {z n : ℕ} (hm : 0 ≤ M)
    (hz : 2 ≤ z) (hn : n ≤ z) (h0 : initial D M (600*lg z)) :
    M/(U n.primesLE)^2/2 ≤ box D n.primesLE 1 1 ∧
      box D n.primesLE 1 1 ≤ 2*(M/(U n.primesLE)^2) := by
  apply at_root hm h0
  by_cases h : 2 ≤ n
  · linarith only [U_upper h,lg_mono (by omega) hn]
  · have he : U n.primesLE = 1 := by
      interval_cases n <;> simp [U]
    linarith [lg_half hz]

end
end Window.Middle
