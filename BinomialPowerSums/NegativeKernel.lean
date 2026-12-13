import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The vertical integrals for the separation argument at a negative row

The height parameter is real. Values exactly at poles are immaterial
to the integrals. The horizontal coordinate a is the real part of z.
-/
namespace BinomialPowerSums.NegativeKernel
open Polynomial MeasureTheory
open scoped Real
noncomputable section

def kernel (c l : ℕ) (z : ℂ) : ℂ :=
  Complex.cos (π * z) ^ c / Complex.sin (π * z) ^ l

def integrand (P : ℚ[X]) (c l : ℕ) (z : ℂ) : ℂ :=
  aeval z P * kernel c l z

def vertical (P : ℚ[X]) (c l : ℕ) (a : ℝ) : ℂ :=
  ∫ y : ℝ, integrand P c l (a + y * Complex.I)

end
end BinomialPowerSums.NegativeKernel
