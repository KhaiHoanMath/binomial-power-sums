import BinomialPowerSums.TorusSeedCoordinates
import BinomialPowerSums.TorusSignedSeedPeriod

/-! # The actual signed period coordinates over the original parameter field -/
namespace BinomialPowerSums.TorusSeedPeriod
open MvPolynomial HarmonicPeriods HarmonicPeriods.SignedBlockCoordinates
open scoped TensorProduct
noncomputable section
local notation "K" => RatFunc ℚ
local notation "e₀" => (0 : (Bool × ℕ) →₀ ℕ)

/-- The normalized signed symbol is the negative square of the two
angular products' difference, in the actual torus coordinate algebra. -/
theorem alternating_symbol_coordinates (d : ℕ) :
    torusCoordinates d ((1 : K) ⊗ₜ[ℚ] TorusHypersurface.alternatingSymbol d) =
      -(spatialVariable d e₀ (.inr false)-spatialVariable d e₀ (.inr true))^2 := by
  let f : TorusHypersurface.Torus d →+* TorusRing d e₀ K :=
    (torusCoordinates d).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have he (i : Fin d) : f (TorusHypersurface.coordinate d i)=
      RelativePeriodAlgebra.coordinate (torusMonomial d e₀ K) (.inl i) :=
    torusCoordinates_coordinate d i
  have hi : f (TorusHypersurface.inverseProduct d)=
      IsLocalization.Away.invSelf (torusMonomial d e₀ K) :=
    torusCoordinates_inverseProduct d
  change f (TorusHypersurface.alternatingSymbol d)=_
  simp only [TorusHypersurface.alternatingSymbol,map_neg,map_pow,map_mul,map_prod,
    map_sub,map_add,map_one,he,hi]
  simp only [spatialVariable,Sum.elim_inr,Bool.false_eq_true,if_false,if_true]
  ring

/-- The one-block denominator equals the original equation exactly;
there is no quadratic extension of the base field or component selection. -/
theorem alternating_equation_coordinates (d : ℕ) :
    torusCoordinates d (GenericHypersurface.equationPolynomial
      (TorusHypersurface.Torus d) (TorusHypersurface.alternatingSymbol d)) =
        spatialPolynomial d e₀ RatFunc.C RatFunc.X (alternatingDenominator e₀) := by
  rw [GenericHypersurface.equationPolynomial,map_sub,map_one,map_mul,
    (torusCoordinates d).commutes,Algebra.TensorProduct.includeRight_apply,
    alternating_symbol_coordinates]
  simp [alternatingDenominator,spatialPolynomial,spatialCoefficient,Polynomial.eval₂_pow]

/-- The actual signed polar complement is the ring of the literal period. -/
def alternatingPolarCoordinates (d : ℕ) :
    Localization.Away (GenericHypersurface.equationPolynomial
      (TorusHypersurface.Torus d) (TorusHypersurface.alternatingSymbol d)) ≃ₐ[K]
        PolarRing d e₀ (alternatingDenominator e₀) :=
  IsLocalization.algEquivOfAlgEquiv _ _ (torusCoordinates d) (by
    rw [Submonoid.map_powers,alternating_equation_coordinates])

@[simp] theorem alternatingPolarCoordinates_algebraMap (d : ℕ) (a : TorusHypersurface.Ambient d) :
    alternatingPolarCoordinates d (algebraMap _ _ a) =
      algebraMap _ _ (torusCoordinates d a) := by
  rw [alternatingPolarCoordinates,IsLocalization.algEquivOfAlgEquiv_eq]

/-- The original signed polar complement in the polynomial coordinates
used by the actual canonical Laurent-period quotient. -/
def alternatingOpenCoordinates (d : ℕ) :
    Localization.Away (GenericHypersurface.equationPolynomial
      (TorusHypersurface.Torus d) (TorusHypersurface.alternatingSymbol d)) ≃ₐ[K]
        RelativeTopDeRham.OpenRing (clearedPole d e₀ (alternatingDenominator e₀)) :=
  (alternatingPolarCoordinates d).trans ((blockOpenEquiv d e₀ _).restrictScalars K)

@[simp] theorem alternatingOpenCoordinates_parameter (d : ℕ) (a : K) :
    alternatingOpenCoordinates d (algebraMap K _ a) = algebraMap K _ a :=
  (alternatingOpenCoordinates d).commutes a

end
end BinomialPowerSums.TorusSeedPeriod
