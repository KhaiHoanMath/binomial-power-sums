import BinomialPowerSums.AffineDirectImageStalk
import BinomialPowerSums.AffineExteriorStalk

/-! # Exterior differentials in a punctured affine stalk

For an affine morphism Spec B → Spec A over K, the stalk of the direct
image of relative forms at x is the exterior Kähler module on the base
change B[(A ∖ x)⁻¹]. Taking B = A[1/t] computes the stalk at a boundary
point as well as at a point of the principal complement.
-/
namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open KaehlerDifferential ProductLogResidue.SplitLaurent
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra A B]
  [Algebra K B] [IsScalarTower K A B]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
private abbrev baseMap := CommRingCat.ofHom (algebraMap A B)
private abbrev baseToK := Spec.map (CommRingCat.ofHom (algebraMap K B))
private abbrev res (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] := ModuleCat.restrictScalars (algebraMap A B)
private abbrev E (q : ℕ) := ModuleCat.of B (⋀[B]^q Ω[B⁄K])
private abbrev formTilde (q : ℕ) :=
  (modulesSpecToSheaf (R := CommRingCat.of B)).obj (tilde (R := CommRingCat.of B) (E (K := K) (B := B) q))
private abbrev imageTilde (q : ℕ) :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} B) (Spec.map (baseMap (A := A) (B := B))).base).obj (formTilde (K := K) (B := B) q)
private abbrev imageForm (q : ℕ) := (TopCat.Sheaf.pushforward (ModuleCat.{u} K) (Spec.map (baseMap (A := A) (B := B))).base).obj
  ((sheafDeRhamComplex (baseToK (K := K) (B := B))).X q)

private def imageTermIso (q : ℕ) :
    (imageForm (K := K) (A := A) (B := B) q).obj ≅
      ((imageTilde (K := K) (A := A) (B := B) q).obj ⋙ res A B) ⋙ res K A := by
  let j := (HomologicalComplex.eval _ _ q).mapIso (algebraPresheafComplexIso (affineAlgebrasIso K B)) ≪≫
    sheafExteriorTildeIso (K := K) (A := B) q
  let g := (sheafToPresheaf _ _).mapIso j ≪≫
    Functor.isoWhiskerRight (tilde.modulesSpecToSheafIso (R := CommRingCat.of B) (E (K := K) (B := B) q)).symm (res K B)
  let p := (Opens.map (Spec.map (baseMap (A := A) (B := B))).base).op
  let e := ModuleCat.restrictScalarsComp' (algebraMap K A) (algebraMap A B) (algebraMap K B)
    (IsScalarTower.algebraMap_eq K A B)
  exact Functor.isoWhiskerLeft p g ≪≫ (Functor.associator p _ _).symm ≪≫
    Functor.isoWhiskerLeft (imageTilde (K := K) (A := A) (B := B) q).obj e ≪≫ (Functor.associator _ _ _).symm

private def stalkRestrict (F : (PrimeSpectrum.Top A).Presheaf (ModuleCat.{u} A)) (x : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) (F ⋙ res K A) x ≅ (res K A).obj (F.stalk x) :=
  let j := (OpenNhds.inclusion (X := PrimeSpectrum.Top A) x).op
  colim.mapIso (Functor.associator j F (res K A)).symm ≪≫ (preservesColimitIso (res K A) (j ⋙ F)).symm

/-- The stalk of the direct image of Kähler forms for an affine morphism,
expressed using an arbitrary model for the localized ring. -/
def affineImageExteriorStalkIso (x : PrimeSpectrum A) (S : Type u) [CommRing S] [Algebra B S]
    [Algebra A S] [Algebra K S] [IsScalarTower A B S] [IsScalarTower K B S] [IsScalarTower K A S]
    [IsLocalization (Algebra.algebraMapSubmonoid B x.asIdeal.primeCompl) S] (q : ℕ) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) (imageForm (K := K) (A := A) (B := B) q).obj x ≅ ModuleCat.of K (⋀[S]^q Ω[S⁄K]) := by
  let L := x.asIdeal.primeCompl
  let M := E (K := K) (B := B) q
  let T := res A B
  let p := exteriorPullback K B S q
  haveI := isLocalizedModule_exteriorPullback (K := K) (B := S) (Algebra.algebraMapSubmonoid B L) q
  let e₁ : (T.obj M) ≃ₗ[A] (⋀[B]^q Ω[B⁄K]) :=
    AddEquiv.toLinearEquiv (R := A) (M := ↑(T.obj M)) (M₂ := (⋀[B]^q Ω[B⁄K])) (AddEquiv.refl _)
      (fun r w ↦ IsScalarTower.algebraMap_smul (M := (⋀[B]^q Ω[B⁄K])) B r w)
  let g := (p.restrictScalars A).comp e₁.toLinearMap
  haveI := IsLocalizedModule.restrictScalars L p
  haveI : IsLocalizedModule L g := (IsLocalizedModule.comp_iff_of_bijective_right _ _ e₁.bijective).2 inferInstance
  let j := IsLocalizedModule.linearEquiv L (LocalizedModule.mkLinearMap L (T.obj M)) g
  let k := AffineDirectImage.stalkIso (baseMap (A := A) (B := B)) M x ≪≫ j.toModuleIso
  let P := (imageTilde (K := K) (A := A) (B := B) q).obj ⋙ T
  let scalarIso : (res K A).obj (ModuleCat.of A (⋀[S]^q Ω[S⁄K])) ≅ ModuleCat.of K (⋀[S]^q Ω[S⁄K]) :=
    (AddEquiv.toLinearEquiv (R := K) (M := ↑((res K A).obj (ModuleCat.of A (⋀[S]^q Ω[S⁄K]))))
      (M₂ := (⋀[S]^q Ω[S⁄K])) (AddEquiv.refl _)
      (fun k v ↦ IsScalarTower.algebraMap_smul (M := (⋀[S]^q Ω[S⁄K])) A k v)).toModuleIso
  exact (TopCat.Presheaf.stalkFunctor (X := PrimeSpectrum.Top A) (ModuleCat.{u} K) x).mapIso (imageTermIso q) ≪≫
    stalkRestrict P x ≪≫ (res K A).mapIso k ≪≫ scalarIso

end
end BinomialPowerSums.UniversalExterior
