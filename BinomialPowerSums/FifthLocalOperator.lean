import BinomialPowerSums.FifthLocalMonodromy
import BinomialPowerSums.HigherFormalLog
import Mathlib.Algebra.CharZero.Infinite

/-!
# Identification of the fifth-power conifold operator

The integer Euler rows used in `FifthLocalMonodromy` are the normal form
of the fifth-power operator after `x=32z-1`. This file proves the exact
polynomial identities behind that change of coordinate. In particular,
the local equation is attached to the prescribed fifth-power operator,
rather than merely sharing its indicial polynomial.
-/

namespace BinomialPowerSums.FifthLocal

open Polynomial RegularSingular
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Ordinary-derivative coefficients of the explicit fifth-power operator,
in ascending order of differentiation. -/
def ordinaryPolynomials : Fin 5 → Polynomial K :=
  ![2*X*(256*X^4-1472*X^3+1904*X^2-7868*X-49),
    X*(7680*X^5-63616*X^4+192352*X^3-252504*X^2-5362*X+49),
    X^2*(12800*X^5-135872*X^4+425704*X^3-419128*X^2-15239*X+343),
    2*X^3*(4*X-7)*(640*X^4-6992*X^3+12103*X^2+596*X-21),
    X^4*(4*X-7)^2*(32*X-1)*(X^2-11*X-1)]

def ordinaryCoefficients (z : K) (i : Fin 5) : K :=
  (ordinaryPolynomials i).eval z

/-- Coefficients in the falling-Euler basis after the conifold change of
coordinate and multiplication by `65536 x³`. -/
def localCoefficients : Fin 5 → Polynomial K :=
  ![X^3*(X+1)*(X^4-180*X^3+7070*X^2-992420*X-1200375),
    X^2*(X+1)*(15*X^5-3901*X^4+368950*X^3-15029850*X^2-42163605*X-23549625),
    X*(X+1)^2*(25*X^5-8367*X^4+817690*X^3-24320670*X^2-82337475*X-34711875),
    2*(X-55)*(X+1)^3*(5*X^4-1728*X^3+91610*X^2+341000*X+75625),
    (X-55)^2*(X+1)^4*(X^2-350*X-1375)]

/-- The first five falling-factorial polynomials, as evaluated symbols. -/
def falling (a : K) : Fin 5 → K :=
  ![1,a,a*(a-1),a*(a-1)*(a-2),a*(a-1)*(a-2)*(a-3)]

omit [CharZero K] in
/-- The normal form identity is an exact polynomial certificate. -/
theorem local_symbol (a : K) :
    (∑ j : Fin 9, X^j.val * C ((rows j.val).eval a) : Polynomial K) =
      ∑ i : Fin 5, localCoefficients i * C (falling a i) := by
  simp [Fin.sum_univ_succ, rows, localCoefficients, falling,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.C_ofNat]
  ring

/-- Exact coefficient transformation under `z=(x+1)/32`; all powers of the
Jacobian and the common factor are included. -/
theorem coordinate_change (x : K) (i : Fin 5) :
    (localCoefficients i).eval x * x^i.val =
      65536*x^3*32^i.val*ordinaryCoefficients ((x+1)/32) i := by
  fin_cases i <;>
    norm_num [localCoefficients, ordinaryCoefficients, ordinaryPolynomials] <;> ring

/-- The same change of coordinate as an identity of coefficient polynomials. -/
theorem coordinate_change_polynomial (i : Fin 5) :
    (localCoefficients i : Polynomial K)*X^i.val =
      65536*X^3*32^i.val*
        (ordinaryPolynomials i).comp (C (1/32)*(X+1)) := by
  apply Polynomial.funext
  intro x
  simpa [ordinaryCoefficients, div_eq_mul_inv, mul_comm] using coordinate_change x i

/-- The Euler symbol of the explicit fifth-power operator. -/
def seedSymbol (z a : K) : K :=
  49*a^4 + z*(-1085*a^4-2002*a^3-1638*a^2-637*a-98) +
    z^2*(-16105*a^4-68044*a^3-102261*a^2-66094*a-15736) +
    z^3*(21000*a^4+68712*a^3+72568*a^2+30072*a+3808) +
    z^4*(-7440*a^4-20256*a^3-23024*a^2-12896*a-2944) +
    z^5*(512*(a+1)^4)

omit [CharZero K] in
/-- Conversion from powers of the Euler derivation to ordinary derivatives,
expressed without dividing by the independent variable. -/
theorem seed_symbol_conversion (z a : K) :
    z^4*seedSymbol z a =
      ∑ i : Fin 5, z^(4-i.val)*ordinaryCoefficients z i*falling a i := by
  simp [seedSymbol, ordinaryCoefficients, ordinaryPolynomials, falling, Fin.sum_univ_succ]
  ring

omit [CharZero K] in
theorem rows_eq_zero_of_ge {n : ℕ} (hn : 9 ≤ n) : (rows n : Polynomial K) = 0 := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+9 := ⟨n-9,by omega⟩
  rfl

omit [CharZero K] in
theorem local_symbol_coeff (j : ℕ) (a : K) :
    (rows j).eval a = ∑ i : Fin 5, (localCoefficients i).coeff j * falling a i := by
  have hh := congrArg (fun p : Polynomial K => p.coeff j) (local_symbol a)
  simp only [finsetSum_coeff, coeff_mul_C] at hh
  rw [← hh]
  by_cases hj : j < 9
  · rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin 9)]
    · simp
    · intro b _ hb
      have he : j ≠ b.val := by intro h; apply hb; exact Fin.ext h.symm
      simp [coeff_X_pow, he]
    · simp
  · rw [rows_eq_zero_of_ge (Nat.le_of_not_gt hj), eval_zero]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have he : j ≠ b.val := by omega
    simp [coeff_X_pow, he]

omit [CharZero K] in
theorem falling_eval (a : K) (i : Fin 5) :
    (FormalLog.fallingPolynomial i.val).eval a = falling a i := by
  fin_cases i <;> simp [FormalLog.fallingPolynomial, falling] <;> ring

/-- Coefficientwise normal form, including all Euler-symbol coefficients. -/
theorem rows_polynomial (j : ℕ) :
    (rows j : Polynomial K) =
      ∑ i : Fin 5, C ((localCoefficients i).coeff j)*FormalLog.fallingPolynomial i.val := by
  apply Polynomial.funext
  intro a
  simpa [falling_eval, Polynomial.eval_finsetSum] using local_symbol_coeff j a

theorem local_symbol_derivative_coeff (j : ℕ) (a : K) :
    (rows j : Polynomial K).derivative.eval a =
      ∑ i : Fin 5, (localCoefficients i).coeff j *
        (FormalLog.fallingPolynomial i.val).derivative.eval a := by
  rw [rows_polynomial]
  simp [Polynomial.derivative_mul, Polynomial.eval_finsetSum]

/-- The actual formal differential operator on `f+g log x` has exactly the
triangular coefficient equations solved in `FifthLocalMonodromy`. -/
theorem operator_coefficients (p : FormalLog.Pair K) :
    FormalLog.coefficients (FormalLog.operator localCoefficients p) =
      logAction rows (FormalLog.coefficients p) :=
  FormalLog.operator_coefficients localCoefficients rows rows_polynomial p

/-- The normalized logarithmic solution really satisfies the prescribed
formal power-series differential equation. -/
theorem constructed_logarithmic_solution :
    FormalLog.operator localCoefficients
      (FormalLog.ofCoefficients (logarithmicSolution : (ℕ → K) × (ℕ → K))) = 0 := by
  apply FormalLog.coefficients_injective
  rw [operator_coefficients, FormalLog.coefficients_ofCoefficients,
    logarithmicSolution_satisfies]
  rfl

/-- All four constructed formal solutions satisfy that differential equation. -/
theorem constructed_solutions (a : Fin 4 → K) :
    FormalLog.operator localCoefficients (FormalLog.ofCoefficients (build a)) = 0 := by
  apply FormalLog.coefficients_injective
  rw [operator_coefficients, FormalLog.coefficients_ofCoefficients, build_satisfies]
  rfl

/-- The ordinary derivative operator after the exact affine change of
coordinate `z=(x+1)/32`. -/
def shiftedOrdinaryOperator (f : PowerSeries K) : PowerSeries K :=
  ∑ i : Fin 5, PowerSeries.C ((32 : K)^i.val)*
    ((ordinaryPolynomials (K := K) i).comp (C ((1 : K)/32)*(X+1)) : PowerSeries K)*
      ((PowerSeries.derivative K)^[i.val]) f

/-- On Taylor series, the local Euler operator is exactly `65536 x³` times
the transformed original ordinary differential operator. -/
theorem local_operator_normalization (f : PowerSeries K) :
    (FormalLog.operator localCoefficients (f,0)).1 =
      PowerSeries.C 65536*PowerSeries.X^3*shiftedOrdinaryOperator f := by
  change (∑ i : Fin 5, (localCoefficients (K := K) i : PowerSeries K)*
    (FormalLog.fallingTheta i.val (f,0)).1) = _
  simp_rw [FormalLog.fallingTheta_taylor]
  rw [shiftedOrdinaryOperator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← Polynomial.coe_X, ← Polynomial.coe_pow,
    ← Polynomial.coe_mul, coordinate_change_polynomial]
  have h65536 : ((65536 : Polynomial K) : PowerSeries K) = 65536 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 65536
  have h32 : ((32 : Polynomial K) : PowerSeries K) = 32 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 32
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    h65536, h32, map_pow, map_ofNat]
  ring

/-- Every constructed Taylor solution solves the actual shifted original
operator, after cancellation of the explicit nonzero normalizing factor. -/
theorem constructed_taylor_solution (a : Fin 3 → K) :
    shiftedOrdinaryOperator (PowerSeries.mk (taylor a)) = 0 := by
  have he : FormalLog.operator localCoefficients (PowerSeries.mk (taylor a),0) = 0 := by
    apply FormalLog.coefficients_injective
    rw [operator_coefficients]
    have hc : FormalLog.coefficients (PowerSeries.mk (taylor a),0) = (taylor a,0) := by
      ext n <;> simp [FormalLog.coefficients]
    rw [hc]
    ext n <;> simp [FormalLog.coefficients,logAction,action_taylor]
  have hh := congrArg Prod.fst he
  rw [local_operator_normalization] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero
    (by norm_num) (pow_ne_zero _ PowerSeries.X_ne_zero))

end
end BinomialPowerSums.FifthLocal
