import BinomialPowerSums.EvenPredecessor
import BinomialPowerSums.FifthOrder

/-! # The second-order obstruction for even powers and the exact sixth order -/

namespace BinomialPowerSums

open Finset Polynomial Filter ArithmeticTransfer

private def dividedPredecessor (r n : ℕ) : ℚ := (ordinary r n : ℚ)/((n : ℚ)+1)

private theorem even_moment_transfer {N r : ℕ} (hr : 3 ≤ r) (he : Even r) (A B C : ℂ[X])
    (h : quadraticRelation (dividedPredecessor r) r N A B C) (a : ℕ) :
    A.eval (-1)*((1-((a : ℂ)+1)*r)*(ordinary r a : ℂ)/((a : ℂ)+1)) +
      B.eval (-1)*(ordinary r (a+1) : ℂ) + C.eval (-1)*((momentSample r (a+1) : ℂ)/((a : ℂ)+1)^2) = 0 := by
  let n (p : ℕ) := p*a+(p-1)
  let c : ℤ := (1-((a : ℤ)+1)*r)*(ordinary r a : ℤ)
  have hg : Tracks (fun p => (ordinary r (n p) : ℚ)/(p : ℚ)) (c : ℚ) := by
    apply tracks_divided
    filter_upwards [eventually_gt_atTop 2] with p h2 hp
    simpa [n,c,mul_assoc] using ordinary_even_predecessor_mod_square hp (by omega) (by omega : 0<r) he a
  have ht : Tracks (fun p => dividedPredecessor r (n p)) ((c : ℚ)/((a : ℚ)+1)) := by
    have H := hg.mul (Tracks.const (((a : ℚ)+1)⁻¹))
    filter_upwards [H] with p H hp
    have hi : (n p : ℚ)+1 = (p : ℚ)*((a : ℚ)+1) := by
      exact_mod_cast (show n p+1=p*(a+1) by dsimp [n]; rw [Nat.mul_succ]; have := hp.pos; omega)
    have hz : dividedPredecessor r (n p) = ((ordinary r (n p) : ℚ)/p)*((a : ℚ)+1)⁻¹ := by
      simp [dividedPredecessor,hi,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
    simpa only [hz,div_eq_mul_inv] using H hp
  simpa [c] using quadratic_moment_transfer hr (dividedPredecessor r) A B C h a ((c : ℚ)/((a : ℚ)+1)) ht

private theorem even_determinant_pos {r : ℕ} (hr : 6 ≤ r) :
    9*r*(2^r)^2+9*r*2^r+3*2^r+2^r*3^r <
      3*(2^r)^2+r*2^r*3^r+16*3^r*r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  let a := 2^(6+k)
  let b := 3^(6+k)
  have hbig : 11*a ≤ b := by
    dsimp [a,b]
    rw [pow_add,pow_add]
    calc
      _ = 704*2^k := by ring
      _ ≤ 729*3^k := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) k)
      _ = _ := by ring
  change 9*(6+k)*a^2+9*(6+k)*a+3*a+a*b < 3*a^2+(6+k)*a*b+16*b*(6+k)
  have ha : 0<a := pow_pos (by decide) _
  have hb : 0<b := pow_pos (by decide) _
  have hsmall : a≤b := by omega
  nlinarith [Nat.mul_le_mul_left ((5+k)*a) hbig, Nat.mul_le_mul_left (9*(6+k)+3) hsmall,
    Nat.zero_le (k*a^2), Nat.zero_le (k*b)]

private theorem even_samples_independent {r : ℕ} (hr : 6 ≤ r) {x y z : ℂ}
    (h1 : (1-r)*x+2*y=0) (h2 : (1-2*r)*x+(2+2^r)*y+(2^r/4)*z=0)
    (h3 : ((1/3-r)*(2+2^r))*x+(2+2*3^r)*y+(4*3^r/9)*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  let a : ℂ := 2^r
  let b : ℂ := 3^r
  have hd : (3*a^2+r*a*b+16*b*r)-(9*r*a^2+9*r*a+3*a+a*b) ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [a,b]
    exact_mod_cast (even_determinant_pos hr).ne'
  change (1-2*r)*x+(2+a)*y+(a/4)*z=0 at h2
  change ((1/3-r)*(2+a))*x+(2+2*b)*y+(4*b/9)*z=0 at h3
  have hx : ((3*a^2+r*a*b+16*b*r)-(9*r*a^2+9*r*a+3*a+a*b))*x=0 := by
    linear_combination 18*((2+a)*(4*b/9)-(2+2*b)*(a/4))*h1 - 18*2*(4*b/9)*h2 + 18*2*(a/4)*h3
  have hx0 := (mul_eq_zero.mp hx).resolve_left hd
  rw [hx0] at h1 h2
  have hy0 : y=0 := by linear_combination h1/2
  rw [hy0] at h2
  have ha : a/4 ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  exact ⟨hx0,hy0,(mul_eq_zero.mp (show (a/4)*z=0 by simpa using h2)).resolve_left ha⟩

private theorem even_moment_roots {N r : ℕ} (hr : 6 ≤ r) (he : Even r) (A B C : ℂ[X])
    (h : quadraticRelation (dividedPredecessor r) r N A B C) :
    A.IsRoot (-1) ∧ B.IsRoot (-1) ∧ C.IsRoot (-1) := by
  have h1 := even_moment_transfer (by omega : 3≤r) he A B C h 0
  have h2 := even_moment_transfer (by omega : 3≤r) he A B C h 1
  have h3 := even_moment_transfer (by omega : 3≤r) he A B C h 2
  norm_num [momentSample, quadraticMoment, ordinary, sum_range_succ, Nat.choose, (by omega : r≠0)] at h1 h2 h3
  let d : ℂ := r.choose 2
  let e : ℂ := 2*d+2*r
  have he' : e ≠ 0 := by
    have hn : (0:ℕ) < 2*r.choose 2+2*r := by omega
    dsimp [e,d]
    exact_mod_cast hn.ne'
  obtain ⟨ha,hb,hc⟩ := even_samples_independent hr (x:=A.eval (-1))
    (y:=B.eval (-1)+d*C.eval (-1)) (z := -e*C.eval (-1))
    (by dsimp [e,d]; linear_combination h1)
    (by dsimp [e,d]; linear_combination h2)
    (by dsimp [e,d]; linear_combination h3)
  have hC0 := (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr he')
  exact ⟨ha,by simpa [hC0] using hb,hC0⟩

/-- No second-order polynomial recurrence for any even ordinary power of exponent at least six. -/
theorem ordinary_even_no_order_two {r : ℕ} (hr : 6 ≤ r) (he : Even r) :
    ¬ HasPolynomialRecurrence (fun n => (ordinary r n : ℂ)) 2 := by
  rintro ⟨P,hP,_,N,h⟩
  have H := quadratic_order_descent (N:=N) (dividedPredecessor r) (fun A B C => even_moment_roots hr he A B C)
    ((X+1)*P 0) (P 1+(2+(r : ℂ[X])*(X+1))*P 2) ((X+1)^2*P 2) (by
      intro n hn
      have hs := h n hn
      simp [sum_range_succ] at hs
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat, eval_natCast, quadraticDifference,
        dividedPredecessor, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one]
      have hn' : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
      linear_combination hs)
  have hX : (X+1 : ℂ[X]) ≠ 0 := by simpa using (X_add_C_ne_zero (1 : ℂ))
  exact hP ((mul_eq_zero.mp H).resolve_left hX)

/-- Every ordinary exponent at least five excludes width two over the complex numbers. -/
theorem ordinary_no_order_two {r : ℕ} (hr : 5 ≤ r) :
    ¬ HasPolynomialRecurrence (fun n => (ordinary r n : ℂ)) 2 := by
  rcases Nat.even_or_odd r with he|ho
  · have h6 : 6≤r := by obtain ⟨k,hk⟩ := he; omega
    exact ordinary_even_no_order_two h6 he
  · exact ordinary_odd_no_order_two hr ho

/-- The least polynomial recurrence order of the ordinary sixth power is three. -/
theorem ordinary_six_least_order : HasLeastRecurrenceOrder (fun n => (ordinary 6 n : ℂ)) 3 := by
  have hzero := no_order_zero (K := ℂ) (u := fun n => (ordinary 6 n : ℂ))
    (fun n => by exact_mod_cast (ordinary_pos 6 n).ne')
  have hlo (d : ℕ) (h : HasPolynomialRecurrence (fun n => (ordinary 6 n : ℂ)) d) : 3 ≤ d := by
    by_contra! hd
    interval_cases d
    · exact hzero h
    · exact ordinary_no_order_one (by decide : 3 ≤ 6) h
    · exact ordinary_no_order_two (by decide : 5 ≤ 6) h
  obtain ⟨d,hd,hrec⟩ := ordinary_order_upper_bound (r := 6) (by decide)
  have hc : HasPolynomialRecurrence (fun n => (ordinary 6 n : ℂ)) d := by
    simpa only [Rat.cast_natCast] using (hrec.of_rational (K := ℂ))
  have hle : d ≤ 3 := hd
  exact ⟨le_antisymm hle (hlo d hc) ▸ hc, fun d h => hlo d h⟩

end BinomialPowerSums
