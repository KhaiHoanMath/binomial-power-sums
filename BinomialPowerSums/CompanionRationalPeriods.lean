import BinomialPowerSums.CompanionPeriodAssembly
import BinomialPowerSums.RegularPeriodKernel

/-! # Rational period integrals for all ordinary and signed companion generating functions -/

namespace BinomialPowerSums.HarmonicPeriods

open Finset MeasureTheory TorusSymbol Companions MvPolynomial Complex
open scoped ComplexConjugate

noncomputable section

/-- The rational kernel of a monomial is integrated over its fixed Haar
torus and independent closed unit cubes after cancellation of all removable poles. -/
def rationalBlockPeriod (s : ℕ) (e : (Bool×ℕ) →₀ ℕ) (x y : ℂ) : ℂ :=
  ∫ z, regularBlockKernel e (x*torusProduct z.1) (y*conj (torusProduct z.1)) z.2
    ∂(torusHaar (Fin s)).prod (blockMeasure e)

/-- A single finite collection of chains realizes both signs at every
deformation index. Each summand uses s torus coordinates and exactly 2j
cube coordinates. The signed parameter is the quadratic pullback −z². -/
theorem companion_rational_periods (s j : ℕ) :
    ∃ P : MvPolynomial (Bool×ℕ) ℚ, IsWeightedHomogeneous (fun v : Bool×ℕ => v.2+1) P (2*j) ∧
      (∀ e ∈ P.support, (∑ i : Block e, (i.1.val.2+1))=2*j) ∧
      ∀ z : ℂ, (2:ℝ)^(s+1)*‖z‖<1 →
      HasSum (fun n : ℕ => (ordinaryCompanion (s+1) j n:ℂ)*z^n)
        (∑ e ∈ P.support,((P.coeff e:ℚ):ℂ)*rationalBlockPeriod s e z z) ∧
      HasSum (fun n : ℕ => (alternatingCompanion (s+1) j n:ℂ)*(-z^2)^n)
        (∑ e ∈ P.support,((P.coeff e:ℚ):ℂ)*rationalBlockPeriod s e (-z) z) := by
  obtain ⟨P,hP,H⟩ := companion_mixed_hasSum s j
  refine ⟨P,hP,fun _ he => block_dimension hP he,?_⟩
  intro z hz
  apply H z (fun x y e => rationalBlockPeriod s e x y)
  intro x y hx hy e _
  apply hasSum_integral_regularBlock
  have hnorm : ‖x‖=‖z‖ := by rcases hx with h|h <;> simp [h]
  rw [hy,hnorm,←two_mul,←mul_assoc,←pow_succ]
  exact hz

end
end BinomialPowerSums.HarmonicPeriods
