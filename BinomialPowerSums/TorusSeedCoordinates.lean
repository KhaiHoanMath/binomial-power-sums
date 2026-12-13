import BinomialPowerSums.TorusSeedPeriod
import BinomialPowerSums.TorusAmbient

/-! # Exact coordinates for the seed polar complement

The empty harmonic block is the original split torus after scalar extension
to `ℚ(z)`. Its literal seed denominator corresponds to `1-z S`, so the
second localization is exactly the complement of the original hypersurface.
-/

namespace BinomialPowerSums.TorusSeedPeriod
open MvPolynomial HarmonicPeriods HarmonicPeriods.SignedBlockCoordinates
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "K" => RatFunc ℚ
local notation "e₀" => (0 : (Bool × ℕ) →₀ ℕ)

private instance empty_cube_fin : IsEmpty (Fin (Fintype.card (CubeIndex e₀))) := by
  rw [empty_cube_card]
  infer_instance

private def indexEquiv (d : ℕ) : Fin d ≃ SpatialIndex d e₀ :=
  (Equiv.sumEmpty (Fin d) (Fin (Fintype.card (CubeIndex e₀)))).symm

private def polynomialCoordinates (d : ℕ) :
    (K ⊗[ℚ] MvPolynomial (Fin d) ℚ) ≃ₐ[K] MvPolynomial (SpatialIndex d e₀) K :=
  (MvPolynomial.algebraTensorAlgEquiv ℚ K).trans (MvPolynomial.renameEquiv K (indexEquiv d))

private theorem polynomialCoordinates_tmul (d : ℕ) (p : MvPolynomial (Fin d) ℚ) :
    polynomialCoordinates d ((1 : K) ⊗ₜ[ℚ] p) =
      MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap ℚ K) p) := by
  rw [polynomialCoordinates,AlgEquiv.trans_apply,MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
  rfl

private theorem polynomialCoordinates_monomial (d : ℕ) :
    polynomialCoordinates d ((1 : K) ⊗ₜ[ℚ] TorusHypersurface.monomial d) =
      torusMonomial d e₀ K := by
  rw [polynomialCoordinates_tmul]
  simp [TorusHypersurface.monomial,torusMonomial]

private def localizedCoordinates (d : ℕ) :
    Localization.Away ((1 : K) ⊗ₜ[ℚ] TorusHypersurface.monomial d) ≃ₐ[K]
      TorusRing d e₀ K :=
  IsLocalization.algEquivOfAlgEquiv _ _ (polynomialCoordinates d) (by
    rw [Submonoid.map_powers,polynomialCoordinates_monomial])

/-- Scalar extension of the original rational torus has precisely the
coordinates of the seed's empty harmonic block. -/
def torusCoordinates (d : ℕ) : TorusHypersurface.Ambient d ≃ₐ[K] TorusRing d e₀ K :=
  (IsLocalization.Away.tensorProductEquivTMulRight ℚ K
    (TorusHypersurface.monomial d) (TorusHypersurface.Torus d)).trans (localizedCoordinates d)

@[simp] theorem torusCoordinates_coordinate (d : ℕ) (i : Fin d) :
    torusCoordinates d ((1 : K) ⊗ₜ[ℚ] TorusHypersurface.coordinate d i) =
      RelativePeriodAlgebra.coordinate (torusMonomial d e₀ K) (.inl i) := by
  rw [torusCoordinates,AlgEquiv.trans_apply,TorusHypersurface.coordinate,
    IsLocalization.Away.tensorProductEquivTMulRight_tmul]
  rw [localizedCoordinates,IsLocalization.algEquivOfAlgEquiv_eq,polynomialCoordinates_tmul]
  simp [RelativePeriodAlgebra.coordinate]

private theorem product_coordinates (d : ℕ) :
    (∏ i : Fin d, RelativePeriodAlgebra.coordinate (torusMonomial d e₀ K) (.inl i)) =
      algebraMap (MvPolynomial (SpatialIndex d e₀) K) (TorusRing d e₀ K)
        (torusMonomial d e₀ K) := by
  simp only [HarmonicPeriods.SignedBlockCoordinates.torusMonomial,map_prod]
  rfl

@[simp] theorem torusCoordinates_inverseProduct (d : ℕ) :
    torusCoordinates d ((1 : K) ⊗ₜ[ℚ] TorusHypersurface.inverseProduct d) =
      IsLocalization.Away.invSelf (torusMonomial d e₀ K) := by
  let f : TorusHypersurface.Torus d →+* TorusRing d e₀ K :=
    (torusCoordinates d).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have he (i : Fin d) : f (TorusHypersurface.coordinate d i)=
      RelativePeriodAlgebra.coordinate (torusMonomial d e₀ K) (.inl i) :=
    torusCoordinates_coordinate d i
  have h := congrArg f (TorusHypersurface.product_inverse d)
  simp only [map_mul,map_prod,he,map_one] at h
  rw [product_coordinates] at h
  exact (IsLocalization.Away.algebraMap_isUnit (torusMonomial d e₀ K)).mul_right_inj.mp
    (h.trans (IsLocalization.Away.mul_invSelf (torusMonomial d e₀ K)).symm)

/-- The ordinary symbol is exactly the sum of the two angular products. -/
theorem ordinary_symbol_coordinates (d : ℕ) :
    torusCoordinates d ((1 : K) ⊗ₜ[ℚ] TorusHypersurface.ordinarySymbol d) =
      spatialVariable d e₀ (.inr false)+spatialVariable d e₀ (.inr true) := by
  let f : TorusHypersurface.Torus d →+* TorusRing d e₀ K :=
    (torusCoordinates d).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have he (i : Fin d) : f (TorusHypersurface.coordinate d i)=
      RelativePeriodAlgebra.coordinate (torusMonomial d e₀ K) (.inl i) :=
    torusCoordinates_coordinate d i
  have hi : f (TorusHypersurface.inverseProduct d)=
      IsLocalization.Away.invSelf (torusMonomial d e₀ K) :=
    torusCoordinates_inverseProduct d
  change f (TorusHypersurface.ordinarySymbol d)=_
  simp only [TorusHypersurface.ordinarySymbol,map_mul,map_prod,map_add,map_one,he,hi]
  simp only [spatialVariable,Sum.elim_inr,Bool.false_eq_true,if_false,if_true]
  ring

/-- The block denominator is the image of the original equation, with no
unit multiple, radical, parameter substitution, or component selection. -/
theorem ordinary_equation_coordinates (d : ℕ) :
    torusCoordinates d (GenericHypersurface.equationPolynomial
      (TorusHypersurface.Torus d) (TorusHypersurface.ordinarySymbol d)) =
        spatialPolynomial d e₀ RatFunc.C RatFunc.X (ordinaryDenominator e₀) := by
  rw [GenericHypersurface.equationPolynomial,map_sub,map_one,map_mul,
    (torusCoordinates d).commutes,Algebra.TensorProduct.includeRight_apply,ordinary_symbol_coordinates]
  simp [ordinaryDenominator,spatialPolynomial,spatialCoefficient]

/-- The actual original ordinary polar complement and the single-block
period algebra are isomorphic over the original parameter field. -/
def ordinaryPolarCoordinates (d : ℕ) :
    Localization.Away (GenericHypersurface.equationPolynomial
      (TorusHypersurface.Torus d) (TorusHypersurface.ordinarySymbol d)) ≃ₐ[K]
        PolarRing d e₀ (ordinaryDenominator e₀) :=
  IsLocalization.algEquivOfAlgEquiv _ _ (torusCoordinates d) (by
    rw [Submonoid.map_powers,ordinary_equation_coordinates])

@[simp] theorem ordinaryPolarCoordinates_algebraMap (d : ℕ) (a : TorusHypersurface.Ambient d) :
    ordinaryPolarCoordinates d (algebraMap _ _ a) =
      algebraMap _ _ (torusCoordinates d a) := by
  rw [ordinaryPolarCoordinates,IsLocalization.algEquivOfAlgEquiv_eq]

/-- Polynomial coordinates for the literal complement. The parameter field
and its structure map are preserved by this algebra isomorphism. -/
def ordinaryOpenCoordinates (d : ℕ) :
    Localization.Away (GenericHypersurface.equationPolynomial
      (TorusHypersurface.Torus d) (TorusHypersurface.ordinarySymbol d)) ≃ₐ[K]
        RelativeTopDeRham.OpenRing (clearedPole d e₀ (ordinaryDenominator e₀)) :=
  (ordinaryPolarCoordinates d).trans ((blockOpenEquiv d e₀ _).restrictScalars K)

@[simp] theorem ordinaryOpenCoordinates_parameter (d : ℕ) (a : K) :
    ordinaryOpenCoordinates d (algebraMap K _ a) = algebraMap K _ a :=
  (ordinaryOpenCoordinates d).commutes a

end
end BinomialPowerSums.TorusSeedPeriod
