import BinomialPowerSums.DeRhamBaseProjectionSheaf
import BinomialPowerSums.AffineKatzOda
import BinomialPowerSums.CanonicalDzDifferential

/-! # Canonical insertion of dz on Zariski sheaves

On regular ℚ(z)-algebras insertion of dz is natural under restriction.
After sheafification it defines a morphism of degree one, with the sign
of the shifted relative de Rham complex, and the projection kills it. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ParameterCotangent
noncomputable section
open scoped ExteriorAlgebra
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false

/-- On a parameter-algebra, the rational algebra structure is the composite. -/
instance (priority := 50) parameterSectionConstants (A : CommAlgCat.{0} K) : Algebra ℚ A :=
  ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra

/-- Compatibility of the native rational-function scalar action with the
induced rational scalars on its section algebras. -/
instance (priority := 50) parameterSectionTower (A : CommAlgCat.{0} K) : IsScalarTower ℚ K A :=
  AffineKatzOda.rationalTower A

private abbrev scal := ModuleCat.restrictScalars (algebraMap ℚ K)

private def dzNat (q : ℕ) :
    formFunctor K q ⋙ scal ⟶ lowerAlgebras ℚ K ⋙ formFunctor ℚ (q+1) where
  app A := ModuleCat.ofHom (X := ((formFunctor K q ⋙ scal).obj A))
    (Y := ((lowerAlgebras ℚ K ⋙ formFunctor ℚ (q+1)).obj A))
    { toFun := canonicalWedgeDz (A := A) q
      map_add' := map_add _
      map_smul' := fun c x => by
        let w : ⋀[A]^q Ω[A⁄K] := x
        change canonicalWedgeDz q ((algebraMap ℚ K c) • w) =
          (algebraMap ℚ A c) • canonicalWedgeDz q w
        rw [← IsScalarTower.algebraMap_smul A (algebraMap ℚ K c), map_smul]
        rfl }
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    LinearMap.congr_fun (canonicalWedgeDz_natural f.hom q).symm x

variable {X : TopCat.{0}} (V : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K)
private abbrev S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
private abbrev absV := V ⋙ lowerAlgebras ℚ K
/-- The natural presheaf map increasing exterior degree by one. -/
abbrev dzP (q : ℕ) := Functor.whiskerLeft V (dzNat q)

/-- Insertion of dz on sheaves, with the relative coefficient space viewed over ℚ. -/
def insertDzSheaf (q : ℕ) :
    (relativeOverBase (k := ℚ) V).X q ⟶ (fromAlgebraPresheaf (absV V)).X (q+1) :=
  S.map (dzP V q)

private theorem presheaf_sign (q : ℕ) :
    dzP V q ≫ presheafDifferential (absV V) (q+1) =
      -(Functor.whiskerRight (presheafDifferential V q) scal ≫ dzP V (q+1)) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun w => LinearMap.congr_fun (canonicalWedgeDz_d (A := V.obj U) q) w

theorem insertDzSheaf_d (q : ℕ) :
    insertDzSheaf V q ≫ (fromAlgebraPresheaf (absV V)).d (q+1) (q+2) =
      -((relativeOverBase (k := ℚ) V).d q (q+1) ≫ insertDzSheaf V (q+1)) := by
  rw [fromAlgebraPresheaf_d]
  simp only [relativeOverBase, CochainComplex.of_d, insertDzSheaf, sheafDifferential]
  rw [← Functor.map_comp, ← Functor.map_comp, presheaf_sign, Functor.map_neg]

theorem presheaf_proj_zero (q : ℕ) :
    dzP V q ≫ Functor.whiskerLeft V (baseProjectionNat (k := ℚ) («K» := K) (q+1)) = 0 := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun w => LinearMap.congr_fun (projection_canonicalWedgeDz (A := V.obj U) q) w

/-- The image of dz lies in the kernel of the projection on sheaves. -/
theorem insertDzSheaf_proj (q : ℕ) :
    insertDzSheaf V q ≫ (baseProjectionSheafComplex (k := ℚ) V).f (q+1) = 0 := by
  change S.map (dzP V q) ≫ S.map (Functor.whiskerLeft V (baseProjectionNat (k := ℚ) («K» := K) (q+1))) = 0
  rw [← Functor.map_comp, presheaf_proj_zero, Functor.map_zero]

end
end BinomialPowerSums.UniversalExterior
