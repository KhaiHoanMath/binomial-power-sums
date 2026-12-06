import BinomialPowerSums.AffineExteriorLocalization
import BinomialPowerSums.UniversalAffineStructure
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The sheaf of exterior Kähler forms on an affine scheme

The unrestricted presheaf of exterior forms agrees on distinguished opens
with the module sheaf attached to the exterior cotangent module. The basis
comparison therefore identifies the actual sheafification with that module
sheaf. No freeness or system of coordinates is required.
-/

namespace BinomialPowerSums.UniversalExterior
open KaehlerDifferential ProductLogResidue.SplitLaurent AffineRegular
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
attribute [local instance 90] AffineRegular.sectionsAlgebra
attribute [local instance 1500] StructureSheaf.openAlgebra

private abbrev basic (a : A) := PrimeSpectrum.basicOpen a
private abbrev exMod (q : ℕ) := ModuleCat.of A (⋀[A]^q Ω[A⁄K])
/-- The standard module sheaf of the exterior cotangent module, over A. -/
def exteriorModuleSheaf (q : ℕ) : (PrimeSpectrum.Top A).Sheaf (ModuleCat A) where
  obj := structurePresheafInModuleCat A (⋀[A]^q Ω[A⁄K])
  property := TopCat.Presheaf.isSheaf_of_iso (tilde.modulesSpecToSheafIso
    (R := CommRingCat.of A) (exMod (K := K) (A := A) q))
    ((modulesSpecToSheaf (R := CommRingCat.of A)).obj
      (tilde (R := CommRingCat.of A) (exMod (K := K) (A := A) q))).property
private abbrev forgetA := ModuleCat.restrictScalars (algebraMap K A)

/-- The tilde sheaf of the ordinary exterior cotangent module, as a sheaf
of vector spaces over the field. -/
abbrev tildeExterior (q : ℕ) := (sheafCompose (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (forgetA (K := K) (A := A))).obj (exteriorModuleSheaf (K := K) (A := A) q)

private instance secTower (U : Opens (PrimeSpectrum.Top A)) : IsScalarTower K A (Sections U) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private abbrev toForm (a : A) (q : ℕ) := exteriorPullback K A (Sections (basic a)) q
private abbrev toTilde (a : A) (q : ℕ) := StructureSheaf.toOpenₗ A (⋀[A]^q Ω[A⁄K]) (basic a)

private instance toTilde_loc (a : A) (q : ℕ) : IsLocalizedModule.Away a (toTilde (K := K) a q) :=
  inferInstanceAs (IsLocalizedModule.Away a (StructureSheaf.toOpenₗ A (⋀[A]^q Ω[A⁄K]) (PrimeSpectrum.basicOpen a)))

private def basisEquiv (a : A) (q : ℕ) :
    (exteriorModuleSheaf (K := K) q).obj.obj (op (basic a)) ≃ₗ[A] (⋀[Sections (basic a)]^q Ω[Sections (basic a)⁄K]) :=
  by
    letI := isLocalizedModule_exteriorPullback (K := K) (B := Sections (basic a)) (Submonoid.powers a) q
    haveI := toTilde_loc (K := K) a q
    let e := IsLocalizedModule.linearEquiv (.powers a) (toTilde (K := K) a q) (toForm (K := K) a q)
    exact e

private theorem basisEquiv_from (a : A) (q : ℕ) (w : exMod (K := K) (A := A) q) :
    basisEquiv a q (toTilde a q w) = toForm a q w := by
  letI := isLocalizedModule_exteriorPullback (K := K) (B := Sections (basic a)) (Submonoid.powers a) q
  exact IsLocalizedModule.linearEquiv_apply (.powers a) (toTilde (K := K) a q) (toForm (K := K) a q) w

private def basisEquivK (a : A) (q : ℕ) :
    (tildeExterior (K := K) q).obj.obj (op (basic a)) ≃ₗ[K] (⋀[Sections (basic a)]^q Ω[Sections (basic a)⁄K]) where
  __ := (basisEquiv (K := K) a q).toAddEquiv
  map_smul' k w := by
    let x : (exteriorModuleSheaf (K := K) q).obj.obj (op (basic a)) := w
    change basisEquiv a q ((algebraMap K A k) • x) = k • basisEquiv a q x
    rw [map_smul, ← algebraMap_smul (Sections (basic a)) (algebraMap K A k), ← algebraMap_smul (Sections (basic a)) k]
    rfl

private theorem pull_smul {R T : Type u} [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    (f : R →ₐ[K] T) (q : ℕ) (a : R) (w : ⋀[R]^q Ω[R⁄K]) :
    pullForm f q (a • w) = f a • pullForm f q w := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  exact (exteriorPullback K R T q).map_smul a w

private theorem pull_trans {R T V : Type u} [CommRing R] [CommRing T] [CommRing V]
    [Algebra K R] [Algebra K T] [Algebra K V] (f : R →ₐ[K] T) (g : T →ₐ[K] V) (q : ℕ) (w : ⋀[R]^q Ω[R⁄K]) :
    pullForm g q (pullForm f q w) = pullForm (g.comp f) q w :=
  congrArg (fun m : (formFunctor K q).obj (CommAlgCat.of K R) ⟶ (formFunctor K q).obj (CommAlgCat.of K V) ↦ m w)
    ((formFunctor K q).map_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom g)).symm

private theorem restrict_from {a b : A} (i : basic b ⟶ basic a) (q : ℕ) (w : exMod (K := K) (A := A) q) :
    pullForm (restrictAlg (K := K) i) q (toForm a q w) = toForm b q w := by
  let f := IsScalarTower.toAlgHom K A (Sections (basic a))
  let g := restrictAlg (K := K) i
  have he : g.comp f = IsScalarTower.toAlgHom K A (Sections (basic b)) := by ext z; rfl
  have hv := pull_trans f g q w
  rw [he] at hv
  simpa only [f, g, pullForm_algebraMap, LinearMap.restrictScalars_apply] using hv

private theorem basisEquiv_res {a b : A} (i : basic b ⟶ basic a) (q : ℕ)
    (w : (exteriorModuleSheaf (K := K) q).obj.obj (op (basic a))) :
    basisEquiv b q ((exteriorModuleSheaf q).obj.map i.op w) =
      pullForm (restrictAlg (K := K) i) q (basisEquiv a q w) := by
  obtain ⟨n,y,hy⟩ := IsLocalizedModule.Away.surj (toTilde (K := K) a q) a w
  let R := Sections (basic a)
  let T := Sections (basic b)
  let g := restrictAlg (K := K) i
  have hR : IsUnit (algebraMap A R (a^n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := R) a).pow n
  have hu : IsUnit (algebraMap A T (a^n)) := hR.map g
  apply hu.smul_left_cancel.mp
  rw [algebraMap_smul]
  calc
    _ = basisEquiv b q ((exteriorModuleSheaf q).obj.map i.op (a^n • w)) := by
      rw [map_smul, map_smul]
    _ = basisEquiv b q (toTilde b q y) := by rw [hy]; rfl
    _ = toForm b q y := basisEquiv_from b q y
    _ = pullForm g q (toForm a q y) := (restrict_from i q y).symm
    _ = pullForm g q (basisEquiv a q (a^n • w)) := by rw [hy,basisEquiv_from]
    _ = _ := by
      rw [map_smul, ← algebraMap_smul R (a^n) (basisEquiv a q w),pull_smul]
      rfl

private def basisExteriorIso (q : ℕ) :
    (inducedFunctor (basic (A := A))).op ⋙ formPresheaf (affineAlgebras K A) q ≅
      (inducedFunctor (basic (A := A))).op ⋙ (tildeExterior (K := K) (A := A) q).obj :=
  (NatIso.ofComponents (fun a ↦ (basisEquivK (K := K) (A := A) a.unop q).toModuleIso) (by
    intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact basisEquiv_res ((inducedFunctor (basic (A := A))).map f.unop) q w)).symm

/-- The exterior cotangent sheaf obtained from sheafifying the unrestricted
ring de Rham complex is canonically the module sheaf on Spec A. -/
def sheafExteriorTildeIso (q : ℕ) :
    formSheaf (affineAlgebras K A) q ≅ tildeExterior q :=
  BasisSheafification.iso (X := PrimeSpectrum.Top A) (K := K) (basic (A := A)) PrimeSpectrum.isBasis_basic_opens
    (formPresheaf (affineAlgebras K A) q) (tildeExterior (K := K) (A := A) q) (basisExteriorIso (K := K) (A := A) q)

/-- Sheafification of exterior differentials on the affine scheme is an
isomorphism on every distinguished open, without a smoothness assumption. -/
theorem isIso_toSheafify_exterior_basic (a : A) (q : ℕ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (PrimeSpectrum.Top A))
      (formPresheaf (affineAlgebras K A) q)).app (op (basic a))) := by
  let h := BasisSheafification.liftBasis_at (X := PrimeSpectrum.Top A) (K := K) (basic (A := A)) PrimeSpectrum.isBasis_basic_opens
    (formPresheaf (affineAlgebras K A) q) (tildeExterior (K := K) (A := A) q) (basisExteriorIso (K := K) (A := A) q) a
  apply (isIso_comp_right_iff _ ((sheafExteriorTildeIso (K := K) (A := A) q).hom.hom.app (op (basic a)))).mp
  have hh : (toSheafify _ (formPresheaf (affineAlgebras K A) q)).app (op (basic a)) ≫
      (sheafExteriorTildeIso (K := K) (A := A) q).hom.hom.app (op (basic a)) =
      (basisExteriorIso (K := K) (A := A) q).hom.app (op a) := h
  rw [hh]
  infer_instance

end
end BinomialPowerSums.UniversalExterior
