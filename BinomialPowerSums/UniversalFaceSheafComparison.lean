import BinomialPowerSums.UniversalDeRhamSheaf
import BinomialPowerSums.UniversalExteriorComparison
import BinomialPowerSums.BasisSheafificationIso
import BinomialPowerSums.FaceStratumSheafRestriction

/-! # The universal sheafified de Rham complex of a face stratum

The Kähler comparison on each distinguished open is compatible with both
restriction and the universal exterior differential. The comparison
therefore extends from this basis to an isomorphism of sheaf complexes
on the spectrum of the face ring. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AffineRegular RelativeTopDeRham FaceStratumDeRham
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
set_option backward.isDefEq.respectTransparency false

/-- The structure sheaf of Spec A, as a presheaf of K-algebras. -/
def affineAlgebras (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    (Opens (PrimeSpectrum.Top A))ᵒᵖ ⥤ CommAlgCat.{u} K where
  obj U := CommAlgCat.of K (Sections U.unop)
  map f := CommAlgCat.ofHom (restrictAlg (K := K) f.unop)
  map_id U := by
    ext a
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((Spec.structureSheaf A).obj.map_id U)) a
  map_comp f g := by
    ext a
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((Spec.structureSheaf A).obj.map_comp f g)) a

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
private abbrev R := FaceRing B E
private abbrev V := affineAlgebras K (R B E)
private abbrev basic : R B E → Opens (PrimeSpectrum.Top (R B E)) := PrimeSpectrum.basicOpen

def faceBasisIso (q : ℕ) :
    (inducedFunctor (basic B E)).op ⋙ formPresheaf (V B E) q ≅
      (inducedFunctor (basic B E)).op ⋙ ((stratumSheafComplex B E).X q).obj :=
  NatIso.ofComponents (fun b => (basicKaehlerForms B E b.unop q).toModuleIso) (by
    intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact basicKaehlerForms_restrict B E ((inducedFunctor (basic B E)).map f.unop) q w)

/-- The sheafification of unrestricted exterior powers is the existing sheaf of face forms. -/
def faceTermIso (q : ℕ) : formSheaf (V B E) q ≅ (stratumSheafComplex B E).X q :=
  BasisSheafification.iso (basic B E) PrimeSpectrum.isBasis_basic_opens _ _ (faceBasisIso B E q)

private theorem unit_faceTerm (q : ℕ) (b : R B E) :
    (toSheafify _ (formPresheaf (V B E) q)).app (op (basic B E b)) ≫
      (faceTermIso B E q).hom.hom.app (op (basic B E b)) =
      (basicKaehlerForms B E b q).toModuleIso.hom :=
  BasisSheafification.liftBasis_at (basic B E) PrimeSpectrum.isBasis_basic_opens _ _ (faceBasisIso B E q) b

/-- The comparison with the full sheafification of the frame-independent
ring de Rham complex on the affine face, including empty intersections. -/
def faceSheafComplexIso :
    fromAlgebraPresheaf (V B E) ≅ stratumSheafComplex B E := by
  refine HomologicalComplex.Hom.isoOfComponents (fun q => faceTermIso B E q) ?_
  rintro q j rfl
  simp only [fromAlgebraPresheaf, CochainComplex.of_d]
  change (faceTermIso B E q).hom ≫ (stratumSheafComplex B E).d q (q+1) =
    sheafDifferential (V B E) q ≫ (faceTermIso B E (q+1)).hom
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((stratumSheafComplex B E).X (q+1)).property
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro b
  let U := op (basic B E b)
  have h := congrArg (fun g => g.app U)
    (toSheafify_naturality (Opens.grothendieckTopology (PrimeSpectrum.Top (R B E))) (presheafDifferential (V B E) q))
  change (toSheafify _ (formPresheaf (V B E) q)).app U ≫
      ((faceTermIso B E q).hom.hom.app U ≫ ((stratumSheafComplex B E).d q (q+1)).hom.app U) =
    (toSheafify _ (formPresheaf (V B E) q)).app U ≫
      ((sheafDifferential (V B E) q).hom.app U ≫ (faceTermIso B E (q+1)).hom.hom.app U)
  change (presheafDifferential (V B E) q).app U ≫ (toSheafify _ _).app U =
    (toSheafify _ _).app U ≫ (sheafDifferential (V B E) q).hom.app U at h
  rw [← Category.assoc, unit_faceTerm, ← Category.assoc, ← h, Category.assoc, unit_faceTerm]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun w => (basicKaehlerForms_universal B E b q w).symm

end
end BinomialPowerSums.UniversalExterior
