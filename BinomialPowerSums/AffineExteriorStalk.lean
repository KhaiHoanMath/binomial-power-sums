import BinomialPowerSums.AffineExteriorSheaf
import BinomialPowerSums.AffineModuleStalk

/-! # Stalks and distinguished-open sections of affine de Rham sheaves -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open KaehlerDifferential ProductLogResidue.SplitLaurent AffineRegular
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
attribute [local instance 90] AffineRegular.sectionsAlgebra
attribute [local instance 1500] StructureSheaf.openAlgebra
private abbrev affineMap := Spec.map (CommRingCat.ofHom (algebraMap K A))
private abbrev coeff (q : ℕ) := ModuleCat.of A (⋀[A]^q Ω[A⁄K])
private abbrev restrictK := ModuleCat.restrictScalars (algebraMap K A)

private def structureTerm (q : ℕ) :
    (sheafDeRhamComplex (affineMap (K := K) (A := A))).X q ≅ formSheaf (affineAlgebras K A) q :=
  (HomologicalComplex.eval _ _ q).mapIso (algebraPresheafComplexIso (affineAlgebrasIso K A))

private def scalarsStalkIso (F : (PrimeSpectrum.Top A).Presheaf (ModuleCat.{u} A)) (x : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) (F ⋙ restrictK (K := K)) x ≅ (restrictK (K := K)).obj (F.stalk x) :=
  colimit.isoColimitCocone ⟨_, isColimitOfPreserves (restrictK (K := K))
    (colimit.isColimit ((OpenNhds.inclusion x).op ⋙ F))⟩

private def underlyingIso {N : Type u} [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N] :
    (restrictK (K := K)).obj (ModuleCat.of A N) ≅ ModuleCat.of K N :=
  (AddEquiv.toLinearEquiv (M := ↑((restrictK (K := K)).obj (ModuleCat.of A N)))
    (M₂ := N) (AddEquiv.refl N) (fun k n ↦ IsScalarTower.algebraMap_smul A k n)).toModuleIso

/-- At a prime of the actual affine scheme, the sheaf obtained from its
structure morphism has stalk the exterior Kähler power of the local
coordinate ring. Any chosen model of that localization may be used. -/
def affineExteriorStalkIso (x : PrimeSpectrum A) (S : Type u) [CommRing S] [Algebra A S]
    [Algebra K S] [IsScalarTower K A S] [IsLocalization x.asIdeal.primeCompl S] (q : ℕ) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) ((sheafDeRhamComplex (affineMap (K := K) (A := A))).X q).obj x ≅
      ModuleCat.of K (⋀[S]^q Ω[S⁄K]) := by
  let M := coeff (K := K) (A := A) q
  let F := exteriorModuleSheaf (K := K) (A := A) q
  let L := x.asIdeal.primeCompl
  let P := exteriorPullback K A S q
  haveI := isLocalizedModule_exteriorPullback (K := K) (B := S) L q
  let e := IsLocalizedModule.linearEquiv L (LocalizedModule.mkLinearMap L M) P
  let h := AffineModuleStalk.iso A M x ≪≫ e.toModuleIso
  let j := structureTerm (K := K) (A := A) q ≪≫ sheafExteriorTildeIso q
  exact (TopCat.Presheaf.stalkFunctor (ModuleCat K) x).mapIso ((sheafToPresheaf _ _).mapIso j) ≪≫
    scalarsStalkIso F.obj x ≪≫ (restrictK (K := K)).mapIso h ≪≫ underlyingIso

/-- Evaluation of the sheafified de Rham complex on a distinguished open
gives exactly the exterior powers of Kähler differentials of its function
ring. -/
def affineBasicExteriorIso (a : A) (q : ℕ) :
    ((sheafDeRhamComplex (affineMap (K := K) (A := A))).X q).obj.obj (op (PrimeSpectrum.basicOpen a)) ≅
      ModuleCat.of K (⋀[Sections (PrimeSpectrum.basicOpen a)]^q Ω[Sections (PrimeSpectrum.basicOpen a)⁄K]) := by
  haveI := isIso_toSheafify_exterior_basic (K := K) a q
  exact ((sheafSections _ _).obj (op (PrimeSpectrum.basicOpen a))).mapIso (structureTerm q) ≪≫
    (asIso ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (formPresheaf (affineAlgebras K A) q)).app (op (PrimeSpectrum.basicOpen a)))).symm

/-- Under the principal-open identification the sheaf differential is the
universal de Rham differential of the actual localized ring. -/
theorem affineBasicExteriorIso_d (a : A) (q : ℕ) :
    ((sheafDeRhamComplex (affineMap (K := K) (A := A))).d q (q+1)).hom.app (op (PrimeSpectrum.basicOpen a)) ≫
      (affineBasicExteriorIso (K := K) a (q+1)).hom =
      (affineBasicExteriorIso (K := K) a q).hom ≫ ModuleCat.ofHom (deRhamDifferential (A := K)
        (B := Sections (PrimeSpectrum.basicOpen a)) q) := by
  let U := op (PrimeSpectrum.basicOpen a)
  let V := affineAlgebras K A
  let E := algebraPresheafComplexIso (affineAlgebrasIso K A)
  have h₁ := congrArg (fun m ↦ m.hom.app U) (E.hom.comm q (q+1))
  have h₂ := NatTrans.congr_app (toSheafify_naturality (Opens.grothendieckTopology (PrimeSpectrum.Top A))
    (presheafDifferential V q)) U
  haveI := isIso_toSheafify_exterior_basic (K := K) a q
  haveI := isIso_toSheafify_exterior_basic (K := K) a (q+1)
  apply (cancel_mono ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (formPresheaf V (q+1))).app U)).mp
  simp only [affineBasicExteriorIso, Iso.trans_hom, Category.assoc, Iso.symm_hom, asIso_inv,
    IsIso.inv_hom_id, Category.comp_id]
  rw [h₂]
  simp only [IsIso.inv_hom_id_assoc]
  exact h₁.symm

end
end BinomialPowerSums.UniversalExterior
