module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! # The quartic determinant square-class obstruction

The quartic symmetric form has determinant `(X² (1 - 12 X - 64 X²))³`.
Its simple zero at `1/16` has odd multiplicity after cubing. Therefore no
rational-function square can turn this determinant into a nonzero
constant. This is the explicit arithmetic obstruction needed to detect
the nontrivial determinant character of the actual quartic solution field.
-/

@[expose] public section

namespace BinomialPowerSums.SeedQuarticDeterminantContinuation

open Polynomial
noncomputable section

variable {K : Type*} [Field K]

theorem rootMultiplicity_power (a : K) (p : K[X]) (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    simpa only [map_one] using rootMultiplicity_C (1 : K) a
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
    ring

/-- Odd root multiplicity prevents a polynomial from becoming a
nonzero constant after multiplication by a rational-function square. -/
theorem no_square_times_polynomial_constant (a : K) (p : K[X])
    (hp : p ≠ 0) (hodd : Odd (p.rootMultiplicity a)) (c : K) (hc : c ≠ 0) :
    ¬∃ w : RatFunc K,
      w ^ 2 * algebraMap K[X] (RatFunc K) p = RatFunc.C c := by
  rintro ⟨w, hw⟩
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hw
    apply hc
    apply RatFunc.C_injective
    simpa only [map_zero] using hw.symm
  have hd : algebraMap K[X] (RatFunc K) w.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero w.denom_ne_zero
  have hclear :
      (algebraMap K[X] (RatFunc K) w.num) ^ 2 * algebraMap K[X] (RatFunc K) p =
        RatFunc.C c * (algebraMap K[X] (RatFunc K) w.denom) ^ 2 := by
    rw [← RatFunc.num_div_denom w, div_pow, div_mul_eq_mul_div] at hw
    exact (div_eq_iff (pow_ne_zero 2 hd)).mp hw
  have he : w.num ^ 2 * p = C c * w.denom ^ 2 := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul, map_pow, RatFunc.algebraMap_C] using hclear
  have hr := congrArg (rootMultiplicity a) he
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 (RatFunc.num_ne_zero hw0)) hp),
    rootMultiplicity_power a w.num (RatFunc.num_ne_zero hw0) 2,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero 2 w.denom_ne_zero)),
    rootMultiplicity_C, rootMultiplicity_power a w.denom w.denom_ne_zero 2] at hr
  obtain ⟨t, ht⟩ := hodd
  omega

/-- The rational polynomial appearing in the actual quartic symmetric
form and Wronskian equation. -/
def determinantFactor : ℂ[X] := X ^ 2 * (1 - 12 * X - 64 * X ^ 2)

theorem determinantFactor_ne_zero : determinantFactor ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero 2 X_ne_zero)
  intro h
  have he := congrArg (eval (0 : ℂ)) h
  norm_num at he

/-- The determinant factor has a simple zero at the finite quartic
singularity `1/16`; its factor `X²` contributes no multiplicity there. -/
theorem determinantFactor_simple_root :
    determinantFactor.rootMultiplicity (1 / 16 : ℂ) = 1 := by
  let p : ℂ[X] := 1 - 12 * X - 64 * X ^ 2
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (eval (0 : ℂ)) h
    norm_num [p] at he
  have hpos : 0 < p.rootMultiplicity (1 / 16 : ℂ) := by
    apply (rootMultiplicity_pos hp).mpr
    norm_num [p, Polynomial.IsRoot]
  have hle : ¬1 < p.rootMultiplicity (1 / 16 : ℂ) := by
    intro h
    have he := ((one_lt_rootMultiplicity_iff_isRoot hp).mp h).2
    norm_num [p, Polynomial.IsRoot, derivative_sub, derivative_mul] at he
  have hm : p.rootMultiplicity (1 / 16 : ℂ) = 1 := by omega
  have hx : (X : ℂ[X]).rootMultiplicity (1 / 16 : ℂ) = 0 :=
    rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot])
  change (X ^ 2 * p).rootMultiplicity (1 / 16 : ℂ) = 1
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hp),
    rootMultiplicity_power _ X X_ne_zero 2, hx, hm]
  norm_num

/-- The actual quartic determinant cannot be made constant by the square
of any rational function, for every nonzero complex constant. -/
theorem determinant_not_rational_square (c : ℂ) (hc : c ≠ 0) :
    ¬∃ w : RatFunc ℂ,
      w ^ 2 * (algebraMap ℂ[X] (RatFunc ℂ) determinantFactor) ^ 3 = RatFunc.C c := by
  have ho : Odd ((determinantFactor ^ 3).rootMultiplicity (1 / 16 : ℂ)) := by
    rw [rootMultiplicity_power _ determinantFactor determinantFactor_ne_zero 3,
      determinantFactor_simple_root]
    decide
  simpa only [map_pow] using no_square_times_polynomial_constant
    (1 / 16 : ℂ) (determinantFactor ^ 3) (pow_ne_zero 3 determinantFactor_ne_zero) ho c hc

end
end BinomialPowerSums.SeedQuarticDeterminantContinuation
