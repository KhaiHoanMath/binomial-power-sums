import BinomialPowerSums.QuadraticRows
import BinomialPowerSums.FourthOrder

/-! # A uniform second-order obstruction for odd binomial powers

The quadratic difference of consecutive rows, divided by the square of
the index, has a third independent prime-row specialization. This excludes
second-order recurrences over the complex numbers by polynomial descent.
-/

namespace BinomialPowerSums

open Polynomial Filter Finset ArithmeticTransfer

private def quadraticDifference (r n : ℕ) : ℚ :=
  ((ordinary r (n+2) : ℚ) - (2+(r : ℚ)*((n : ℚ)+1))*(ordinary r (n+1) : ℚ))/((n : ℚ)+1)^2

private def momentSample (r a : ℕ) : ℤ :=
  (r.choose 2 : ℤ)*(a : ℤ)^2*(ordinary r a : ℤ) - (2*(r.choose 2 : ℤ)+2*r)*(quadraticMoment r a : ℤ)

private theorem tracks_square_quotient (x : ℕ → ℤ) (c : ℤ)
    (h : ∀ p : ℕ, p.Prime → (x p : ZMod (p^3)) = (p : ZMod (p^3))^2*(c : ZMod (p^3))) :
    Tracks (fun p => (x p : ℚ)/(p : ℚ)^2) (c : ℚ) := by
  filter_upwards [] with p hp
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((p^3 : ℕ) : ℤ) ∣ x p - (p : ℤ)^2*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [h p hp]
  obtain ⟨z,hz⟩ := hd
  have he : (x p : ℚ) - (p : ℚ)^2*(c : ℚ) = (p : ℚ)^3 * (z : ℚ) := by exact_mod_cast hz
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : (x p : ℚ)/(p : ℚ)^2 - (c : ℚ) = (p : ℚ)*(z : ℚ) := by
    field_simp
    linear_combination he
  rw [hr, padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
    (padicNorm.padicNorm_p_lt_one hp.one_lt)

private def quadraticRelation (r N : ℕ) (A B C : ℂ[X]) : Prop := ∀ n ≥ N,
    A.eval (n : ℂ)*(ordinary r n : ℂ) + B.eval (n : ℂ)*(ordinary r (n+1) : ℂ) +
      C.eval (n : ℂ)*(quadraticDifference r n : ℂ) = 0

private theorem moment_transfer {N r : ℕ} (hr : 3 ≤ r) (ho : Odd r) (A B C : ℂ[X]) (h : quadraticRelation r N A B C)
    (a : ℕ) :
    A.eval (-1)*(ordinary r a : ℂ) + B.eval (-1)*(ordinary r (a+1) : ℂ) +
      C.eval (-1)*((momentSample r (a+1) : ℂ)/((a : ℂ)+1)^2) = 0 := by
  let n (p : ℕ) := p*a+(p-1)
  let S := a+1
  have hS : (S : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have idx (p : ℕ) (hp : p.Prime) : n p+1 = p*S := by dsimp [n,S]; rw [Nat.mul_succ]; have := hp.pos; omega
  have ht : Tracks (fun p => (n p : ℚ)) (-1) := by
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using
      (tracks_of_residues (fun p => (n p : ℤ)) (-1) (by
        filter_upwards [] with p hp
        simp [n, Nat.cast_sub hp.pos]))
  have hu : Tracks (fun p => (ordinary r (n p) : ℚ)) (ordinary r a : ℚ) := by
    apply tracks_of_residues (fun p => (ordinary r (n p) : ℤ)) (ordinary r a : ℤ)
    filter_upwards [eventually_gt_atTop 2] with p h2 hp
    simp only [Int.cast_natCast, n]
    rw [ordinary_lucas hp (by omega : 0 < r) a (p-1) (by omega),
      ordinary_pred_prime_odd hp (by omega) ho, mul_one]
  have hv : Tracks (fun p => (ordinary r (n p+1) : ℚ)) (ordinary r S : ℚ) := by
    apply tracks_of_residues (fun p => (ordinary r (n p+1) : ℤ)) (ordinary r S : ℤ)
    filter_upwards [] with p hp
    simp only [Int.cast_natCast,idx p hp]
    simpa using ordinary_lucas hp (by omega : 0<r) S 0 hp.pos
  let x (p : ℕ) : ℤ := (ordinary r (p*S+1) : ℤ) - (2+(r : ℤ)*(p : ℤ)*S)*(ordinary r (p*S) : ℤ)
  have hx : Tracks (fun p => (x p : ℚ)/(p : ℚ)^2) (momentSample r S : ℚ) := by
    apply tracks_square_quotient
    intro p hp
    simpa [x,momentSample] using ordinary_power_mod_cube hr hp S
  have hw : Tracks (fun p => quadraticDifference r (n p)) ((momentSample r S : ℚ)/(S : ℚ)^2) := by
    have hs := hx.mul (Tracks.const ((S : ℚ)^2)⁻¹)
    filter_upwards [hs] with p H hp
    have hi : (n p : ℚ)+1 = (p : ℚ)*S := by exact_mod_cast idx p hp
    have hi' : n p+2 = p*S+1 := by have := idx p hp; omega
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have he : quadraticDifference r (n p) = ((x p : ℚ)/(p : ℚ)^2)*((S : ℚ)^2)⁻¹ := by
      simp only [quadraticDifference,x,idx p hp,hi',hi,Int.cast_sub,Int.cast_add,Int.cast_mul,
        Int.cast_ofNat,Int.cast_natCast]
      field_simp
    simpa only [he,div_eq_mul_inv] using H hp
  let P : Fin 3 → ℂ[X] := ![A,B,C]
  let v : Fin 3 → ℕ → ℚ := ![fun p => ordinary r (n p), fun p => ordinary r (n p+1),
    fun p => quadraticDifference r (n p)]
  let w : Fin 3 → ℚ := ![ordinary r a,ordinary r S,(momentSample r S : ℚ)/(S : ℚ)^2]
  have hw' (i : Fin 3) : Tracks (v i) (w i) := by fin_cases i <;> first | exact hu | exact hv | exact hw
  have hR : ∀ᶠ p : ℕ in atTop, p.Prime → ∑ i, (P i).eval ((n p : ℚ) : ℂ)*(v i p : ℂ) = 0 := by
    filter_upwards [eventually_ge_atTop (N+1)] with p hp _
    simpa [Fin.sum_univ_three,P,v] using h (n p) (by dsimp [n]; omega)
  simpa [Fin.sum_univ_three,P,w,S] using transfer_samples P ht hw' hR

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
    (h : quadraticRelation r N A B C) : A.IsRoot (-1) ∧ B.IsRoot (-1) ∧ C.IsRoot (-1) := by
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

private theorem odd_order_zero {N r : ℕ} (hr : 5 ≤ r) (ho : Odd r) (A B C : ℂ[X]) (h : quadraticRelation r N A B C) : A = 0 := by
  by_contra hA
  obtain ⟨h1,h2,h3⟩ := moment_roots hr ho A B C h
  obtain ⟨A',ha⟩ := dvd_iff_isRoot.2 h1
  obtain ⟨B',hb⟩ := dvd_iff_isRoot.2 h2
  obtain ⟨C',hc⟩ := dvd_iff_isRoot.2 h3
  have hA' : A' ≠ 0 := by rintro rfl; simp [ha] at hA
  have hdeg : A'.natDegree < A.natDegree := by
    rw [ha, Polynomial.natDegree_mul (X_sub_C_ne_zero _) hA', natDegree_X_sub_C]
    omega
  have h' : quadraticRelation r N A' B' C' := by
    intro n hn
    have hs := h n hn
    rw [ha,hb,hc] at hs
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hs
    have hne : (n : ℂ) - -1 ≠ 0 := by rw [sub_neg_eq_add]; exact_mod_cast Nat.succ_ne_zero n
    apply (mul_eq_zero.mp _).resolve_left hne
    linear_combination hs
  exact hA' (odd_order_zero hr ho A' B' C' h')
termination_by A.natDegree
decreasing_by exact hdeg

/-- No eventual second-order polynomial recurrence exists over the complex numbers. -/
theorem ordinary_odd_no_order_two {r : ℕ} (hr : 5 ≤ r) (ho : Odd r) : ¬ HasPolynomialRecurrence (fun n => (ordinary r n : ℂ)) 2 := by
  rintro ⟨P,hP,_,N,h⟩
  apply hP
  apply odd_order_zero (N:=N) hr ho (P 0) (P 1+(2+(r : ℂ[X])*(X+1))*P 2) ((X+1)^2*P 2)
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
