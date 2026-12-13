import BinomialPowerSums.HigherFormalLogCube
import BinomialPowerSums.FifthConifoldSeed

/-! # A length-four Frobenius solution of the actual fifth-power equation

The indicial polynomial at zero is `49 θ⁴`. Three triangular equations
construct a solution whose leading logarithmic coefficient is the seed.
-/
namespace BinomialPowerSums.FifthFrobenius
open Polynomial PowerSeries RegularSingular FormalLogCube FifthLocal
noncomputable section

def solve (b : ℕ → ℚ) : ℕ → ℚ :=
  RegularSingular.solve seedRows 1 (fun _ => 0) b

theorem solve_equation (b : ℕ → ℚ) (hb : b 0 = 0) :
    RegularSingular.action seedRows (solve b) = b := by
  apply RegularSingular.action_solve
  · intro n hn k hk
    have hn' : n = 0 := by omega
    have hk' : k = 0 := by omega
    subst n
    subst k
    norm_num [seedRows]
  · intro n hn
    have h : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [seedRows,h]
  · intro n hn
    have hn' : n = 0 := by omega
    simpa [hn'] using hb

theorem derivative_action_zero (k : ℕ) (hk : k ≤ 3) (u : ℕ → ℚ) :
    RegularSingular.action (rowDerivative seedRows k) u 0 = 0 := by
  interval_cases k <;>
    norm_num [RegularSingular.action,rowDerivative,seedRows,
      Function.iterate_succ_apply',Polynomial.derivative_mul]

def leading : ℕ → ℚ := fun n => (ordinary 5 n : ℚ)
def second : ℕ → ℚ := solve (-3 • RegularSingular.action (rowDerivative seedRows 1) leading)
def first : ℕ → ℚ := solve (-(2 • RegularSingular.action (rowDerivative seedRows 1) second +
  3 • RegularSingular.action (rowDerivative seedRows 2) leading))
def constant : ℕ → ℚ := solve (-(RegularSingular.action (rowDerivative seedRows 1) first +
  RegularSingular.action (rowDerivative seedRows 2) second +
  RegularSingular.action (rowDerivative seedRows 3) leading))

theorem leading_equation : RegularSingular.action seedRows leading = 0 :=
  seed_coefficient_equation
theorem second_equation : RegularSingular.action seedRows second =
    -3 • RegularSingular.action (rowDerivative seedRows 1) leading := by
  apply solve_equation
  simp [Pi.smul_apply,derivative_action_zero 1 (by decide)]
theorem first_equation : RegularSingular.action seedRows first =
    -(2 • RegularSingular.action (rowDerivative seedRows 1) second +
      3 • RegularSingular.action (rowDerivative seedRows 2) leading) := by
  apply solve_equation
  simp [derivative_action_zero 1 (by decide),derivative_action_zero 2 (by decide)]
theorem constant_equation : RegularSingular.action seedRows constant =
    -(RegularSingular.action (rowDerivative seedRows 1) first +
      RegularSingular.action (rowDerivative seedRows 2) second +
      RegularSingular.action (rowDerivative seedRows 3) leading) := by
  apply solve_equation
  simp [derivative_action_zero 1 (by decide),derivative_action_zero 2 (by decide),
    derivative_action_zero 3 (by decide)]

def solutionCoefficients : Fin 4 → ℕ → ℚ := ![constant,first,second,leading]
def solution : Quad ℚ := ofCoefficients solutionCoefficients

theorem solution_coefficients_equation : FormalLogCube.action seedRows solutionCoefficients = 0 := by
  funext i n
  fin_cases i <;>
    simp [FormalLogCube.action,solutionCoefficients,constant_equation,first_equation,
      second_equation,leading_equation]
  ring

/-- A solution of the actual fifth-power Euler operator, constructed over ℚ. -/
theorem solution_equation : FormalLogCube.operator seedFallingCoefficients solution = 0 := by
  apply FormalLogCube.coefficients_injective
  rw [FormalLogCube.operator_coefficients seedFallingCoefficients seedRows seed_rows_polynomial,
    solution,coefficients_ofCoefficients,solution_coefficients_equation]
  rfl

@[simp] theorem leading_zero : leading 0 = 1 := by simp [leading,ordinary]
theorem leading_ne_zero : solution 3 ≠ 0 := by
  intro hz
  have h := congrArg (PowerSeries.coeff 0) hz
  simp [solution,ofCoefficients,solutionCoefficients] at h

end
end BinomialPowerSums.FifthFrobenius
