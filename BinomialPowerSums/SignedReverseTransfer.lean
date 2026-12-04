import BinomialPowerSums.AlternatingDigitExpansion
import BinomialPowerSums.AlternatingDigitCoefficients
import BinomialPowerSums.SignedSparseRows

/-! # Reverse transfer for every normalized alternating binomial sum

The signed prime-digit congruences test the homogeneous Taylor residual
on every even high row. The sparse rows immediately above odd primes
separate all its symmetric coefficients of degrees below `r-1`.
-/

namespace BinomialPowerSums

open Finset Filter Polynomial Companions AlternatingDigitExpansion

/-- Every eventual rational-polynomial recurrence of the signed seed
annihilates every admissible signed deformation companion from its first index. -/
theorem alternating_reverse_transfer {r m : ℕ} (_hr : 2 ≤ r)
    (P : Fin (m+1) → ℚ[X])
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℚ)*(alternating r (n+i.val):ℚ) = 0)
    (J : ℕ) (hJ : 2*J+1 < r) (b : ℕ) :
    ∑ i, (P i).eval (b:ℚ)*alternatingCompanion r J (b+i.val) = 0 := by
  have separate (d : ℕ) (hd : d+1 < r) (q : ℕ → ℚ)
      (hP : ∀ a j : ℚ, PowerSeries.coeff d (digitResidual P r b a j) =
        ∑ h ∈ range (d/2+1), q (2*h)*a^(d-2*h)*(2*j-a)^(2*h))
      (hlo : ∀ e < d, ∀ a j : ℚ, PowerSeries.coeff e (digitResidual P r b a j)=0) :
      ∀ k : ℕ, 2*k ≤ d → q (2*k)=0 := by
    apply SignedMobius.coefficients_zero_of_signed_rows r d hd q
    intro A hA
    have H := weighted_digit_residual_zero P hrec A b d hA (by omega)
      (fun j _ e he ↦ hlo e he (2*A:ℕ) j)
    simp only [hP, Nat.cast_mul, Nat.cast_ofNat, pow_add] at H
    have H' : (-1:ℚ)^A * (∑ j ∈ range (2*A+1), (-1:ℚ)^j*((2*A).choose j:ℚ)^r *
          (∑ h ∈ range (d/2+1), q (2*h)*(2*A:ℚ)^(d-2*h)*(2*(j:ℚ)-2*A)^(2*h))) = 0 := by
      rw [mul_sum]
      simpa only [mul_assoc] using H
    exact (mul_eq_zero.mp H').resolve_left (pow_ne_zero _ (by norm_num))
  have vanish (d : ℕ) (hd : d+1 < r) :
      ∀ a j : ℚ, PowerSeries.coeff d (digitResidual P r b a j) = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      obtain ⟨q,hq,_⟩ := digitResidual_homogeneous P r b d
      have hz := separate d hd q hq (fun e he ↦ ih e he (by omega))
      intro a j
      rw [hq]
      apply sum_eq_zero
      intro k hk
      rw [hz k (by have := mem_range.mp hk; omega),zero_mul,zero_mul]
  obtain ⟨q,hq,ht⟩ := digitResidual_homogeneous P r b (2*J)
  have hz := separate (2*J) hJ q hq (fun e he ↦ vanish e (by omega)) J le_rfl
  rw [ht J rfl] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (by norm_num))

end BinomialPowerSums
