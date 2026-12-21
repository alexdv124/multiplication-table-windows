import Window.Middle.Transfer

namespace Window.Middle
open Finset
noncomputable section


theorem root_exists (X d : ℕ) (hd : 0 < d) (hx : 0 < X) :
    ∃ a : ℕ, 0 < a ∧ a^d ≤ X ∧ X < (a+1)^d := by
  let P (a : ℕ) := a^d ≤ X
  have h1 : P 1 := by simpa [P] using (show 1 ≤ X from hx)
  let a := Nat.findGreatest P X
  have ha : P a := Nat.findGreatest_spec hx h1
  refine ⟨a,Nat.le_findGreatest hx h1,ha,?_⟩
  by_contra! h
  have hle := (Nat.le_self_pow hd.ne' (a+1)).trans h
  exact Nat.findGreatest_is_greatest (P:=P) (n:=X) (Nat.lt_succ_self a) hle h

private theorem growth {Z k b e : ℕ} (hz : 4 ≤ Z) (hbk : 2*e ≤ b+1)
    (hk : k^2 < (Z+1)^e) : 2^(b+1)*k ≤ Z^(b+1) := by
  have hz0 : 0 < Z := by omega
  have hk' : k^2 ≤ Z^(e*2) := by
    rw [Nat.mul_comm e,pow_mul]
    exact hk.le.trans (Nat.pow_le_pow_left (by nlinarith) _)
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm (b+1) 2,pow_mul]
  calc
    _ = 4^(b+1)*k^2 := by norm_num
    _ ≤ Z^(b+1)*Z^(b+1) := Nat.mul_le_mul (Nat.pow_le_pow_left hz _)
      (hk'.trans (Nat.pow_le_pow_right hz0 (by omega)))
    _ = _ := by rw [← pow_add,show b+1+(b+1) = 2*(b+1) by omega]

private theorem width {Z N k b : ℕ} (hz : 4 ≤ Z) (hn : k < N)
    (hw : k^b < (N-k)^(b+1)) (hk : 2^(b+1)*k ≤ Z^(b+1)) :
    k ≤ Z*(k-k^2/N) := by
  have hw0 : 0 < N-k := by omega
  have h1 : 2*k ≤ Z*(N-k) := by
    apply (Nat.pow_le_pow_iff_left (n:=b+1) (by omega)).mp
    rw [mul_pow,mul_pow,pow_succ k,← mul_assoc]
    nlinarith only [Nat.mul_le_mul hk hw.le]
  have he : N ≤ Z*(N-k) := by
    rcases le_total N (2*k) with h|h
    · exact h.trans h1
    · exact le_trans (by omega : N ≤ 2*(N-k)) (Nat.mul_le_mul_right _ (by omega))
  have hp : 0 < N := by omega
  have ht : k^2/N ≤ k := by
    rw [Nat.div_le_iff_le_mul hp]
    have h2 := Nat.mul_le_mul_left k hn.le
    rw [sq]; omega
  have h2 : k*(N-k) ≤ (k-k^2/N)*N := by
    have h3 := congrArg (· * N) (Nat.sub_add_cancel ht)
    have h4 := congrArg (k * ·) (Nat.sub_add_cancel hn.le)
    nlinarith only [Nat.div_mul_le_self (k^2) N,h3,h4]
  apply Nat.le_of_mul_le_mul_right _ hp
  nlinarith only [Nat.mul_le_mul_left k he,Nat.mul_le_mul_left Z h2]

private theorem low_bound {A k N : ℕ} (hn : k < N) (hn' : N^2 < k^3)
    (ha : A^20 ≤ k) : A^6*A^4 ≤ k^2/N := by
  rw [Nat.le_div_iff_mul_le (show 0 < N by omega)]
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [mul_pow,← pow_add,← pow_mul]
  apply le_trans (Nat.mul_le_mul ha hn'.le)
  exact le_of_eq (by ring)

private theorem half_exp {k A l d : ℕ} (hA : 0 < A) (h : l*2 ≤ d) (ha : A^d ≤ k^2) :
    A^l ≤ k := by
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hA h).trans ha

theorem parameters {N k A Z b d e : ℕ} (hn : k < N) (h0 : 4^e < k)
    (hw : k^b < (N-k)^(b+1)) (hn' : N^2 < k^3)
    (hd : 300 ≤ d) (he : e = 200*d) (hb : 2*e ≤ b+1)
    (ha : A^d ≤ k^2) (ha' : k^2 < (A+1)^d)
    (hz : Z^e ≤ k^2) (hz' : k^2 < (Z+1)^e) :
    RangeOK (k^2/N) k A Z (A^6) := by
  have hz4 : 4 ≤ Z := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show Z+1 ≤ 4 from h) e
    nlinarith
  have hz0 : 0 < Z := by omega
  have hza : Z^200 ≤ A := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show A+1 ≤ Z^200 from h) d
    rw [← pow_mul,← he] at h1
    omega
  have h8 : 8 ≤ A := by
    have hl := (Nat.pow_le_pow_left hz4 2).trans
      ((Nat.pow_le_pow_right hz0 (show 2 ≤ 200 by decide)).trans hza)
    omega
  have hpos : 0 < A := by omega
  have hk : A^150 ≤ k := half_exp hpos hd ha
  refine ⟨by omega,hza,le_rfl,?_,low_bound hn hn' ((Nat.pow_le_pow_right (by omega)
    (show 20 ≤ 150 by decide)).trans hk),width hz4 hn hw (growth hz4 hb hz')⟩
  apply le_trans (Nat.mul_le_mul_right _ h8)
  rw [← pow_mul,← pow_succ']
  exact (Nat.pow_le_pow_right (by omega) (show 6*23+1 ≤ 150 by decide)).trans hk

end
end Window.Middle
