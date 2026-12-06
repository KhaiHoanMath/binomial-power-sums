import BinomialPowerSums.UniversalFaceSheafComparison

/-! # The affine structure morphism and its relative de Rham complex

The structure morphism of an affine scheme induces the ordinary algebra
structure on its regular functions. This identifies the sheafified relative
de Rham complex of the face structure morphism with the framed complex
used in the period calculation. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AffineRegular RelativeTopDeRham FaceStratumDeRham
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
set_option backward.isDefEq.respectTransparency false

private abbrev affineStructure (K A : Type u) [Field K] [CommRing A] [Algebra K A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

private theorem affine_constants (U : (Opens (PrimeSpectrum.Top A))ᵒᵖ) (r : K) :
    algebraMap K ((SchemeForms.regularAlgebras (affineStructure K A)).obj U) r =
      algebraMap K ((affineAlgebras K A).obj U) r := by
  let ρ := (Spec.structureSheaf A).obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  have h : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (affineStructure K A).appTop) ≫ ρ =
      CommRingCat.ofHom (algebraMap K A) ≫ CommRingCat.ofHom (algebraMap A (Sections U.unop)) := by
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Scheme.ΓSpecIso_inv]
    rfl
  exact congrArg (fun m : CommRingCat.of K ⟶ _ => m.hom r) h

/-- The K-algebra structure obtained from the structure morphism agrees with
the algebra of regular functions on every Zariski open of its spectrum. -/
def affineAlgebrasIso (K A : Type u) [Field K] [CommRing A] [Algebra K A] :
    SchemeForms.regularAlgebras (affineStructure K A) ≅ affineAlgebras K A :=
  NatIso.ofComponents (fun U => CommAlgCat.isoMk
    (show (SchemeForms.regularAlgebras (affineStructure K A)).obj U ≃ₐ[K] (affineAlgebras K A).obj U from
      { RingEquiv.refl (Sections U.unop) with commutes' := affine_constants U })) (by intros; rfl)

variable {X : TopCat.{u}} {V W : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K}

/-- An isomorphism of algebra presheaves acts on their full de Rham complexes. -/
def algebraPresheafComplexIso (e : V ≅ W) : fromAlgebraPresheaf V ≅ fromAlgebraPresheaf W := by
  let S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)
  refine HomologicalComplex.Hom.isoOfComponents (fun q => S.mapIso (Functor.isoWhiskerRight e (formFunctor K q))) ?_
  rintro q j rfl
  rw [fromAlgebraPresheaf_d, fromAlgebraPresheaf_d]
  change S.map _ ≫ S.map _ = S.map _ ≫ S.map _
  rw [← S.map_comp, ← S.map_comp]
  apply congrArg S.map
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact (pullForm_d (e.hom.app U).hom q).symm

/-- The comparison is an isomorphism with the de Rham complex of the
face scheme over Spec K, functorially constructed from its structure morphism. -/
def faceStructureComplexIso {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) :
    sheafDeRhamComplex (affineStructure K (FaceRing B E)) ≅ stratumSheafComplex B E :=
  algebraPresheafComplexIso (affineAlgebrasIso K (FaceRing B E)) ≪≫ faceSheafComplexIso B E

attribute [local instance] HasDerivedCategory.standard

/-- Applying derived global sections to the canonical comparison identifies
all hypercohomology groups of these two relative de Rham complexes. -/
def faceStructureHyperIso {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) (q : ℤ) :
    hypercohomology (sheafDeRhamComplex (affineStructure K (FaceRing B E))) q ≅
      hypercohomology (stratumSheafComplex B E) q := by
  let e := faceStructureComplexIso B E
  let e' : boundedSheafComplex (sheafDeRhamComplex (affineStructure K (FaceRing B E))) ≅
      boundedSheafComplex (stratumSheafComplex B E) := ObjectProperty.isoMk _
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)
  exact (HomotopyCategory.Plus.quotient _ ⋙ DerivedCategory.Plus.Qh ⋙
    (globalSectionsFunctor K (FaceRing B E)).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (ModuleCat K) q).mapIso e'

end
end BinomialPowerSums.UniversalExterior
