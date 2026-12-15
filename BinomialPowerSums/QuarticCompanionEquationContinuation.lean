import BinomialPowerSums.QuarticJetEuler
import BinomialPowerSums.QuarticOrthogonalForm
import BinomialPowerSums.QuarticJetField

/-!
# Explicit forcing for the actual ordinary quartic companions

The forcing term is a polynomial, with its coefficient fixed by the
first two values of the actual companion.  The ordinary-derivative
operator is identified with the existing Euler-derivative operator.
-/

namespace BinomialPowerSums.QuarticCompanionAffine

open PowerSeries PrimeJet CompanionJets Companions QuarticJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def discrepancy (i : ℕ) : ℚ :=
  ordinaryCompanion 4 i 1 - 2 * ordinaryCompanion 4 i 0

private def eulerSeries (s : ℂ⟦X⟧) := X * derivative ℂ s

private theorem coeff_eulerSeries (n : ℕ) (s : ℂ⟦X⟧) :
    coeff n (eulerSeries s) = n * coeff n s := by
  cases n with
  | zero => simp [eulerSeries]
  | succ n => simp [eulerSeries, coeff_derivative, mul_comm]

theorem companion_euler_equation (i : ℕ) (hi : i < 2) :
    op (series (ordinaryCompanion 4 i)) = emb (X * C (discrepancy i : ℂ)) := by
  let s : ℂ⟦X⟧ := mk fun n => (ordinaryCompanion 4 i n : ℂ)
  have h : eulerSeries (eulerSeries (eulerSeries s)) -
      X * (C 12 * eulerSeries (eulerSeries (eulerSeries s)) +
        C 18 * eulerSeries (eulerSeries s) + C 10 * eulerSeries s + C 2 * s) -
      X * (X * (C 64 * eulerSeries (eulerSeries (eulerSeries s)) +
        C 192 * eulerSeries (eulerSeries s) + C 188 * eulerSeries s + C 60 * s)) =
      X * C (discrepancy i : ℂ) := by
    ext n
    match n with
    | 0 => simp [eulerSeries]
    | 1 =>
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_C_mul,
        coeff_eulerSeries, coeff_zero_X_mul, s, coeff_mk]
      simp [discrepancy]
    | n + 2 =>
      have h' := congrArg (Rat.castHom ℂ) (recurrence i hi n)
      simp only [show ∀ a : ℚ, Rat.castHom ℂ a = (a : ℂ) from fun _ => rfl] at h'
      push_cast at h'
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_C,
        coeff_eulerSeries, s, coeff_mk, Nat.cast_succ, Nat.succ_ne_zero, if_false]
      linear_combination h'
  change op (emb s) = _
  rw [← h, op, δ_u, δ_w]
  simp only [δ_emb]
  simp only [eulerSeries, p, u, w, x, map_sub, map_add, map_mul, map_ofNat]
  ring

def forcingPolynomial (i : ℕ) : K :=
  ((Polynomial.X * Polynomial.C (discrepancy i : ℂ) : Polynomial ℂ) : RatFunc ℂ)

theorem operator_value (a : ℕ → ℚ) :
    (∑ i : Fin 4, inc (QuarticOrthogonal.coefficients (RatFunc.X : K) i) *
      jet a i.val) = op (series a) := by
  have h₁ (k : ℕ) : δ (jet a k) = x * jet a (k + 1) := by
    rw [δ, Derivation.smul_apply, smul_eq_mul, laurentD_jet]
  have h₂ : series a = jet a 0 := rfl
  have hx : inc (RatFunc.X : K) = x := inc_Xr
  symm
  rw [op, δ_u, δ_w, h₂, Fin.sum_univ_four]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h₁, δ_x]
  norm_num [QuarticOrthogonal.coefficients, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, map_mul, map_pow,
    map_ofNat, map_neg, map_add, map_sub, map_one, hx, p, u, w]
  <;> ring

theorem companion_scalar_equation (i : ℕ) (hi : i < 2) :
    (∑ k : Fin 4, inc (QuarticOrthogonal.coefficients (RatFunc.X : K) k) *
      jet (ordinaryCompanion 4 i) k.val) = inc (forcingPolynomial i) := by
  rw [operator_value, companion_euler_equation i hi]
  change _ = (((Polynomial.X * Polynomial.C (discrepancy i : ℂ) : Polynomial ℂ) :
    RatFunc ℂ) : LaurentSeries ℂ)
  rw [← RatFunc.coe_coe, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
  rfl

end
end BinomialPowerSums.QuarticCompanionAffine
