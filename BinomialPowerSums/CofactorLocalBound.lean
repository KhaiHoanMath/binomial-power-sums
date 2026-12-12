import BinomialPowerSums.CofactorTensorRing
import BinomialPowerSums.CofactorTruncation

/-! # Unconditional estimates for the signed maximal minors

The cyclic quotient is constructed over the polynomial ring itself.
No localization or passage to a power series ring is needed.
-/

namespace BinomialPowerSums.Cofactor
open Polynomial TensorRing
noncomputable section

/-- Degree and prescribed divisors of every centered minor after
removing the common product over all negative rows. -/
theorem signed_minor_bound {r q m n : ℕ}
    (c d ε : ℚ[X]) (a : Fin (n + 1))
    (hr : 0 < r) (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r + 1) / 2 else r / 2)
    (hN : n = r*(q*m)/2 + 1)
    (hc : 2*c = X + ((q*m : ℕ) : ℚ[X])) (hd : 2*d = 1) (hε : ε = if q = 1 then 1 else -1) :
    ∃ Q : ℚ[X], signedMinor (centeredMatrix r q m n c d ε) a =
        factorProduct (q*m) (commonOrder r q) * Q ∧
      factorProduct (q*m) (fun M ↦ residualOrder r q M a.val (q*m-M)) ∣ Q ∧
      (Q ≠ 0 → (Q.natDegree : ℤ) ≤ degreeAfterCancellation r q m) := by
  obtain ⟨Q,hQ,hfac,hdeg⟩ :=
    truncated_minor_estimate c d ε a hr hn ha hq hm hN hc hd hε
      (x r) (y r) (σ r) (coords r) (x_nil r) (y_nil r) (generate r)
      (σ_x r) (σ_y r) (multiplication r) (interchange r)
  refine ⟨(-1)^a.val * Q, ?_, dvd_mul_of_dvd_right hfac _, ?_⟩
  · rw [signedMinor, hQ, mul_left_comm]
  · intro hne
    have hq' : Q ≠ 0 := right_ne_zero_of_mul hne
    have hp := hdeg (hQ.symm ▸ mul_ne_zero (factorProduct_monic _ _).ne_zero hq')
    rw [natDegree_mul (by simp) hq', natDegree_pow, natDegree_neg, natDegree_one,
      mul_zero, zero_add]
    exact hp

/-- In the two allowed widths the truncated length in the determinant
bound gives exactly the positive part in the statement of Theorem A.3. -/
theorem exponent_formula {r q m j i : ℕ} (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r+1)/2 else r/2) (hj : 0 < j) (hl : j ≤ q*m) :
    let d : ℤ := (r:ℤ) - 1 - (4/q:ℕ) * ((q*m-j:ℕ):ℤ)
    residualOrder r q (q*m-j) i j = if q*i < j then (-d).toNat else d.toNat := by
  dsimp only [residualOrder, cutoff]
  rcases hq with rfl | rfl <;> norm_num at hm hl ⊢ <;> split <;> omega

end
end BinomialPowerSums.Cofactor
