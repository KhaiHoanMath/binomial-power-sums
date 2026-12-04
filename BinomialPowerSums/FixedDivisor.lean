import BinomialPowerSums.Denominators
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Recovering the fixed divisor from the signed rows

For any odd common divisor of the signed binomial power sums, the power map on
integers modulo the divisor is the identity. The argument works for composite
moduli, which also excludes odd prime squares by evaluating at the prime.
-/

namespace BinomialPowerSums

open Finset

private def cofactor (q i : ℕ) := (q+1).choose (i+2) / q

private theorem cofactor_mul {q i : ℕ} (hq : q.Prime) (hi : i + 2 < q) :
    q * cofactor q i = (q+1).choose (i+2) := by
  apply Nat.mul_div_cancel'
  exact hq.dvd_choose hi (by omega) (by omega)

private theorem successor_not_prime {q : ℕ} (hodd : Odd q) (hq : 2 < q) :
    ¬ (q+1).Prime := by
  intro h
  have he : 2 ∣ q+1 := by obtain ⟨u, hu⟩ := hodd; exact ⟨u+1, by omega⟩
  have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp he
  omega

private theorem successor_factors_lt {q p : ℕ} (hodd : Odd q) (hq : 2 < q)
    (hp : p.Prime) (hd : p ∣ q+1) : p < q := by
  have hle := Nat.le_of_dvd (by omega : 0 < q+1) hd
  by_contra hn
  rcases (by omega : p = q ∨ p = q + 1) with rfl | rfl
  · obtain ⟨a, ha⟩ := hd
    have ha2 : 2 ≤ a := by
      by_contra h
      interval_cases a <;> simp_all
    nlinarith
  · exact successor_not_prime hodd hq hp

private theorem cofactor_factors_lt {q i p : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hq3 : 2 < q) (hi : i + 2 < q) (hp : p.Prime) (hd : p ∣ cofactor q i) : p < q := by
  have hc := cofactor_mul hq hi
  have hdc : p ∣ (q+1).choose (i+2) := hc ▸ hd.trans (dvd_mul_left _ _)
  have hdf : p ∣ (q+1).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (by omega : i+2 ≤ q+1)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdc _) _
  have hle := hp.dvd_factorial.mp hdf
  by_contra hn
  rcases (by omega : p = q ∨ p = q+1) with rfl | rfl
  · have hsq : p ^ 2 ∣ (p+1).choose (i+2) := by
      rw [← hc, sq]
      exact Nat.mul_dvd_mul_left p hd
    have hpos := Nat.choose_pos (by omega : i+2 ≤ p+1)
    have hval := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hsq
    have hbound := Nat.factorization_choose_le_one (k := i+2) (by nlinarith : p+1 < p^2)
    omega
  · exact successor_not_prime hodd hq3 hp

private theorem pow_nat_eq_of_factors {e r x : ℕ} (hr : 0 < r)
    (hf : ∀ p, p.Prime → p ∣ x → (p : ZMod e)^r = p) : (x : ZMod e)^r = x := by
  by_cases hx : x = 0
  · simp [hx, hr.ne']
  have hprod (l : List ℕ) (h : ∀ p ∈ l, (p : ZMod e)^r = p) :
      ((l.prod : ℕ) : ZMod e)^r = l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.prod_cons, Nat.cast_mul, mul_pow]
      rw [h a (by simp), ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
  have hh := hprod x.primeFactorsList (fun p hp =>
    hf p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  simpa [Nat.prod_primeFactorsList hx] using hh

/-- Split off the two endpoints and the two adjacent coefficients from the row `q+1`. -/
private theorem signed_row_split {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime)
    (hodd : Odd q) (hq3 : 2 < q) (r : ℕ) :
    (∑ k ∈ range (q+2), (-1 : R)^k * (((q+1).choose k : ℕ) : R)^r) =
        2 - 2*((q+1 : ℕ) : R)^r +
          (q : R)^r * ∑ i ∈ range (q-2), (-1 : R)^(i+2) * (cofactor q i : R)^r := by
  let f (k : ℕ) := (-1 : R)^k * (((q+1).choose k : ℕ) : R)^r
  have hprefix : ∑ k ∈ range q, f k =
      f 0 + f 1 + ∑ i ∈ range (q-2), f (i+2) := by
    have hh := sum_range_add f 2 (q-2)
    rw [show 2+(q-2) = q by omega] at hh
    simpa [sum_range_succ, Nat.add_comm 2] using hh
  have hmid : (∑ i ∈ range (q-2), f (i+2)) =
      (q : R)^r * ∑ i ∈ range (q-2), (-1 : R)^(i+2) * (cofactor q i : R)^r := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    dsimp [f]
    have hic := cofactor_mul hq (show i+2 < q by have := mem_range.mp hi; omega)
    rw [← hic, Nat.cast_mul, mul_pow]
    ring
  change (∑ k ∈ range (q+2), f k) = _
  rw [sum_range_succ, sum_range_succ, hprefix, hmid]
  simp only [f, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow,
    mul_one, pow_one, Nat.choose_one_right, Nat.choose_succ_self_right, Nat.choose_self,
    hodd.neg_one_pow, pow_succ (-1 : R) q]
  ring

private theorem signed_cofactors_sum {q : ℕ} (hq : q.Prime) (hodd : Odd q) (hq3 : 2 < q) :
    (∑ i ∈ range (q-2), (-1 : ℤ)^(i+2) * (cofactor q i : ℤ)) = 2 := by
  have hsum : (∑ k ∈ range (q+2), (-1 : ℤ)^k * (((q+1).choose k : ℕ) : ℤ)) = 0 := by
    simpa using (add_pow (-1 : ℤ) 1 (q+1)).symm
  have h := signed_row_split (R := ℤ) hq hodd hq3 1
  simp only [pow_one, hsum, Nat.cast_add, Nat.cast_one] at h
  have hqpos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  apply mul_left_cancel₀ hqpos.ne' (b := (∑ i ∈ range (q-2),
      (-1 : ℤ)^(i+2) * (cofactor q i : ℤ))) (a := (q : ℤ))
  linarith

/-- Every odd common divisor of all positive rows makes the `r`th power map on
integer residues the identity. The modulus may itself be a prime power. -/
theorem pow_eq_of_odd_common_divisor {e r : ℕ} (he : Odd e) (hr : 2 ≤ r)
    (h : ∀ n, 0 < n → (e : ℤ) ∣ alternating r n) (x : ℕ) : (x : ZMod e)^r = x := by
  have hz (n : ℕ) (hn : 0 < n) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mpr (h n hn)
  have h2 : (2 : ZMod e)^r = 2 := by
    have hh := hz 1 (by decide)
    simp [alternating, sum_range_succ] at hh
    linear_combination hh
  have hu : IsUnit (2 : ZMod e) := (ZMod.isUnit_iff_coprime 2 e).mpr he.coprime_two_left
  have primes (q : ℕ) (hq : q.Prime) : (q : ZMod e)^r = q := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases hq2 : q = 2
      · simpa [hq2] using h2
      have hodd := hq.odd_of_ne_two hq2
      have hq3 : 2 < q := by have := hq.two_le; omega
      have hsucc : ((q+1 : ℕ) : ZMod e)^r = (q+1 : ℕ) := by
        apply pow_nat_eq_of_factors (by omega)
        intro p hp hd
        exact ih p (successor_factors_lt hodd hq3 hp hd) hp
      have hmid : (∑ i ∈ range (q-2), (-1 : ZMod e)^(i+2) * (cofactor q i : ZMod e)^r) = 2 := by
        have hc (i : ℕ) (hi : i ∈ range (q-2)) : (cofactor q i : ZMod e)^r = cofactor q i := by
          apply pow_nat_eq_of_factors (by omega)
          intro p hp hd
          exact ih p (cofactor_factors_lt hq hodd hq3 (by have := mem_range.mp hi; omega) hp hd) hp
        calc
          _ = ∑ i ∈ range (q-2), (-1 : ZMod e)^(i+2) * (cofactor q i : ZMod e) :=
            sum_congr rfl fun i hi => by rw [hc i hi]
          _ = 2 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod e) (signed_cofactors_sum hq hodd hq3)
      obtain ⟨b, hb⟩ := hodd
      let n := b+1
      have hn : 2*n = q+1 := by dsimp [n]; omega
      have hfull : (∑ k ∈ range (q+2), (-1 : ZMod e)^k * (((q+1).choose k : ℕ) : ZMod e)^r) = 0 := by
        have hh := hz n (by dsimp [n]; omega)
        simp only [alternating, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_sum, Int.cast_natCast, hn] at hh
        exact (isUnit_one.neg.pow n).mul_right_inj.mp (by simpa using hh)
      have hrow := signed_row_split (R := ZMod e) hq ⟨b, hb⟩ hq3 r
      rw [hfull, hsucc, hmid, Nat.cast_add, Nat.cast_one] at hrow
      apply hu.mul_right_inj.mp
      linear_combination -hrow
  exact pow_nat_eq_of_factors (by omega) (fun p hp _ => primes p hp)

end BinomialPowerSums
