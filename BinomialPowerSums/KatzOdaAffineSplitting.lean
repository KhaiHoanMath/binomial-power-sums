import BinomialPowerSums.KatzOdaGradedSplitting
import BinomialPowerSums.KatzOdaSheaves
import BinomialPowerSums.AffineKatzOda
import BinomialPowerSums.UniversalAffineStructure

/-! # The spatial splitting over an affine scheme

A regular lift of the parameter derivation acts on all rings of sections.
The corresponding spatial sections of the exterior projection commute
with restrictions, giving a degreewise splitting on sheaves. -/

namespace BinomialPowerSums.ParameterCotangent
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra AffineRegular
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A (rationalParameter.deriv r))

private instance (U : Opens (PrimeSpectrum.Top A)) : Algebra ℚ (Sections U) :=
  ((algebraMap K (Sections U)).comp (algebraMap ℚ K)).toAlgebra

include hP in
theorem sectionParameter_rule (U : Opens (PrimeSpectrum.Top A)) (r : K) :
    sectionDerivation P U (algebraMap K (Sections U) r) =
      algebraMap K (Sections U) (rationalParameter.deriv r) := by
  exact (sectionDerivation_algebraMap P U (algebraMap K A r)).trans
    (congrArg (algebraMap A (Sections U)) (hP r))

private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev V (A : Type) [CommRing A] [Algebra K A] := affineAlgebras K A
private abbrev absV (A : Type) [CommRing A] [Algebra K A] := V A ⋙ lowerAlgebras ℚ K
private abbrev relP (A : Type) [CommRing A] [Algebra K A] (q : ℕ) := formPresheaf (V A) q ⋙ res
private abbrev Sh (A : Type) [CommRing A] :=
  presheafToSheaf (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (ModuleCat.{0} ℚ)
private abbrev projP (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :
    formPresheaf (absV A) q ⟶ relP A q := Functor.whiskerLeft (V A) (baseProjectionNat q)

/-- Degreewise spatial lift on the algebra presheaf. -/
def sectionLiftP (q : ℕ) : relP A q ⟶ formPresheaf (absV A) q where
  app U := ModuleCat.ofHom (X := (relP A q).obj U) (Y := (formPresheaf (absV A) q).obj U)
    { toFun := spatialSection (sectionDerivation P U.unop) (sectionParameter_rule P hP U.unop) q
      map_add' := map_add _
      map_smul' := fun c x => by
        let w : ⋀[Sections U.unop]^q Ω[Sections U.unop⁄K] := x
        let s := spatialSection (sectionDerivation P U.unop) (sectionParameter_rule P hP U.unop) q
        change s ((algebraMap ℚ K c) • w) = (algebraMap ℚ (Sections U.unop) c) • s w
        rw [← IsScalarTower.algebraMap_smul (Sections U.unop) (algebraMap ℚ K c), map_smul]
        rfl }
  naturality U W f := ModuleCat.hom_ext <| LinearMap.ext fun w =>
    (LinearMap.congr_fun (spatialSection_natural _ (sectionParameter_rule P hP U.unop)
      _ (sectionParameter_rule P hP W.unop) (restrictAlg («K» := K) f.unop)
      (sectionDerivation_res P f.unop) q) w).symm

private theorem sectionLiftP_proj (q : ℕ) : sectionLiftP P hP q ≫ projP A q = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext <| LinearMap.ext fun w =>
    projection_spatialSection (sectionDerivation P U.unop) (sectionParameter_rule P hP U.unop) w

/-- Degreewise splitting of the Katz–Oda projection on an affine scheme. -/
def sectionLift (q : ℕ) :
    (relativeOverBase (k := ℚ) (V A)).X q ⟶ (fromAlgebraPresheaf (absV A)).X q :=
  (Sh A).map (sectionLiftP P hP q)

theorem sectionLift_proj (q : ℕ) :
    sectionLift P hP q ≫ (baseProjectionSheafComplex (k := ℚ) (V A)).f q = 𝟙 _ := by
  change (Sh A).map _ ≫ (Sh A).map (projP A q) = 𝟙 _
  rw [← Functor.map_comp, sectionLiftP_proj, (Sh A).map_id]

end
end BinomialPowerSums.ParameterCotangent
