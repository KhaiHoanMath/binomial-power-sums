import BinomialPowerSums.QuadraticTransfer
import BinomialPowerSums.FourthOrder

/-! # A uniform second-order obstruction for odd binomial powers

The quadratic difference of consecutive rows, divided by the square of
the index, has a third independent prime-row specialization. This excludes
second-order recurrences over the complex numbers by polynomial descent.
-/

namespace BinomialPowerSums

open Polynomial Filter Finset ArithmeticTransfer

private theorem moment_transfer {N r : ℕ} (hr : 3 ≤ r) (ho : Odd r) (A B C : ℂ[X])
    (h : quadraticRelation (fun n => ordinary r n) r N A B C) (a : ℕ) :
    A.eval (-1)*(ordinary r a : ℂ) + B.eval (-1)*(ordinary r (a+1) : ℂ) +
      C.eval (-1)*((momentSample r (a+1) : ℂ)/((a : ℂ)+1)^2) = 0 := by
  apply quadratic_moment_transfer hr (fun n => ordinary r n) A B C h a (ordinary r a)
  apply tracks_of_residues (fun p => (ordinary r (p*a+(p-1)) : ℤ)) (ordinary r a : ℤ)
  filter_upwards [eventually_gt_atTop 2] with p h2 hp
  simp only [Int.cast_natCast]
  rw [ordinary_lucas hp (by omega : 0 < r) a (p-1) (by omega),
    ordinary_pred_prime_odd hp (by omega) ho, mul_one]

private theorem moment_determinant_pos (r : ℕ) (h : 5 ≤ r) :
    9*2^r+9*(2^r)^2 < 2^r*3^r+16*3^r := by
  by_cases h5 : r=5
  · subst r; decide
  have h6 : 6 ≤ r := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h6
  have h23 : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  have hbig : 10*2^(6+k) ≤ 3^(6+k) := by
    rw [pow_add,pow_add]
    calc
      _ = 640*2^k := by ring
      _ ≤ 729*3^k := Nat.mul_le_mul (by decide) h23
      _ = _ := by ring
  have hsmall : 2^(6+k) ≤ 3^(6+k) := Nat.pow_le_pow_left (by decide) _
  have hpos : 0 < 3^(6+k) := pow_pos (by decide) _
  nlinarith [Nat.mul_le_mul_left (2^(6+k)) hbig]

private theorem moment_samples_independent {r : ℕ} (hr : 5 ≤ r) {x y z : ℂ}
    (h1 : x+2*y=0) (h2 : 2*x+(2+2^r)*y+(2^r/4)*z=0)
    (h3 : (2+2^r)*x+(2+2*3^r)*y+(4*3^r/9)*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  let a : ℂ := 2^r
  let b : ℂ := 3^r
  have hd : a*b+16*b-(9*a+9*a^2) ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [a,b]
    exact_mod_cast (moment_determinant_pos r hr).ne'
  change 2*x+(2+a)*y+(a/4)*z=0 at h2
  change (2+a)*x+(2+2*b)*y+(4*b/9)*z=0 at h3
  have hz : (a*b+16*b-(9*a+9*a^2))*z=0 := by
    linear_combination (-18*(a-2))*(h3-(2+a)*h1) + 18*(2*b-2-2*a)*(h2-2*h1)
  have hz0 := (mul_eq_zero.mp hz).resolve_left hd
  rw [hz0] at h2
  have hy : (a-2)*y=0 := by linear_combination h2-2*h1
  have ha : a-2 ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [a]
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < r by omega)
    exact_mod_cast (show (2:ℕ)^r ≠ 2 by simpa using hh.ne')
  have hy0 := (mul_eq_zero.mp hy).resolve_left ha
  exact ⟨by simpa [hy0] using h1,hy0,hz0⟩

private theorem moment_roots {N r : ℕ} (hr : 5 ≤ r) (ho : Odd r) (A B C : ℂ[X])
    (h : quadraticRelation (fun n => ordinary r n) r N A B C) : A.IsRoot (-1) ∧ B.IsRoot (-1) ∧ C.IsRoot (-1) := by
  have h1 := moment_transfer (by omega : 3≤r) ho A B C h 0
  have h2 := moment_transfer (by omega : 3≤r) ho A B C h 1
  have h3 := moment_transfer (by omega : 3≤r) ho A B C h 2
  norm_num [momentSample, quadraticMoment, ordinary, sum_range_succ, Nat.choose, (by omega : r≠0)] at h1 h2 h3
  let d : ℂ := r.choose 2
  let e : ℂ := 2*d+2*r
  have he : e ≠ 0 := by
    have hn : (0:ℕ) < 2*r.choose 2+2*r := by omega
    dsimp [e,d]
    exact_mod_cast hn.ne'
  obtain ⟨ha,hb,hc⟩ := moment_samples_independent hr (x:=A.eval (-1))
    (y:=B.eval (-1)+d*C.eval (-1)) (z := -e*C.eval (-1))
    (by dsimp [e,d]; linear_combination h1)
    (by dsimp [e,d]; linear_combination h2)
    (by dsimp [e,d]; linear_combination h3)
  have hC0 := (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr he)
  exact ⟨ha,by simpa [hC0] using hb,hC0⟩

/-- No eventual second-order polynomial recurrence exists over the complex numbers. -/
theorem ordinary_odd_no_order_two {r : ℕ} (hr : 5 ≤ r) (ho : Odd r) : ¬ HasPolynomialRecurrence (fun n => (ordinary r n : ℂ)) 2 := by
  rintro ⟨P,hP,_,N,h⟩
  apply hP
  apply quadratic_order_descent (N:=N) (fun n => ordinary r n) (fun A B C => moment_roots hr ho A B C) (P 0) (P 1+(2+(r : ℂ[X])*(X+1))*P 2) ((X+1)^2*P 2)
  intro n hn
  have hs := h n hn
  simp [sum_range_succ] at hs
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, eval_natCast, quadraticDifference,
    Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]
  have hn' : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  linear_combination hs

end BinomialPowerSums
