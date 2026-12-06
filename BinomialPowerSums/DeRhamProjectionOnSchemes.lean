import BinomialPowerSums.DeRhamBaseProjectionSheaf
import BinomialPowerSums.UniversalAffineStructure
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The absolute and relative structure morphisms

If X → Spec K lies over a field tower k → K, its absolute de Rham
complex is formed using the composite X → Spec k. Restricting scalars
on the target commutes with sheafification. Together these identify
the two endpoints of the canonical projection on sheaf complexes. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
/-- The composite structure morphism to the smaller field. -/
abbrev absoluteStructure (k : Type u) [Field k] [Algebra k K] :=
  p ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))

private theorem sameConstant (U : (Opens X)ᵒᵖ) (a : k) :
    algebraMap k ((SchemeForms.regularAlgebras (absoluteStructure p k)).obj U) a =
      algebraMap k ((SchemeForms.regularAlgebras p ⋙ lowerAlgebras k K).obj U) a := by
  let ρ := X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  have h : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (absoluteStructure p k).appTop) ≫ ρ =
      CommRingCat.ofHom (algebraMap k K) ≫ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) ≫ ρ := by
    dsimp only [absoluteStructure]
    rw [Scheme.Hom.comp_appTop]
    simp only [Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun m : CommRingCat.of k ⟶ _ => m.hom a) h

/-- Restricting the sheaf of regular K-algebras to k gives the structure
algebras obtained from the actual absolute structure morphism. -/
def structureAlgebrasBaseIso :
    SchemeForms.regularAlgebras (absoluteStructure p k) ≅ SchemeForms.regularAlgebras p ⋙ lowerAlgebras k K :=
  NatIso.ofComponents (fun U => CommAlgCat.isoMk
    (show (SchemeForms.regularAlgebras (absoluteStructure p k)).obj U ≃ₐ[k]
      (SchemeForms.regularAlgebras p ⋙ lowerAlgebras k K).obj U from
      { RingEquiv.refl (X.presheaf.obj U) with commutes' := sameConstant p U })) (by intros; rfl)

variable {T : TopCat.{u}} (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{u} K)

abbrev restrictVectorSheaves (k K : Type u) [Field k] [Field K] [Algebra k K] (T : TopCat.{u}) :=
  sheafCompose (Opens.grothendieckTopology T) (ModuleCat.restrictScalars (algebraMap k K))

instance restrictVectorSheaves_additive : (restrictVectorSheaves k K T).Additive where
  map_add := rfl

/-- The relative complex over k is the ordinary relative complex over K
with its vector sheaves restricted to k. -/
def relativeOverBaseIso : relativeOverBase (k := k) V ≅
    ((restrictVectorSheaves k K T).mapHomologicalComplex (.up ℕ)).obj (fromAlgebraPresheaf V) := by
  let J := Opens.grothendieckTopology T
  let R := ModuleCat.restrictScalars (algebraMap k K)
  have : J.PreservesSheafification R := by
    constructor
    intro P Q f h
    change J.W (Functor.whiskerRight f R)
    rw [J.W_iff_isLocallyBijective] at h ⊢
    refine ⟨⟨fun x y hxy => h.1.equalizerSieve_mem x y hxy⟩,
      ⟨fun y => h.2.imageSieve_mem y⟩⟩
  let e : _ ≅ _ := sheafComposeNatIso J R (sheafificationAdjunction J (ModuleCat K)) (sheafificationAdjunction J (ModuleCat k))
  refine HomologicalComplex.Hom.isoOfComponents (fun q => e.app (formPresheaf V q)) ?_
  rintro q j rfl
  change e.hom.app (formPresheaf V q) ≫ (restrictVectorSheaves k K T).map ((fromAlgebraPresheaf V).d q (q+1)) =
    (relativeOverBase (k := k) V).d q (q+1) ≫ e.hom.app (formPresheaf V (q+1))
  rw [fromAlgebraPresheaf_d]
  simp only [relativeOverBase, CochainComplex.of_d]
  exact (e.hom.naturality (presheafDifferential V q)).symm

/-- The canonical projection from Ω^•_{X/k} to Ω^•_{X/K}, interpreted as
a morphism of complexes of k-vector sheaves. -/
def absoluteRelativeProjection :
    sheafDeRhamComplex (absoluteStructure p k) ⟶
      ((restrictVectorSheaves k K (TopCat.of X)).mapHomologicalComplex (.up ℕ)).obj (sheafDeRhamComplex p) :=
  (algebraPresheafComplexIso (structureAlgebrasBaseIso (k := k) p)).hom ≫
    schemeBaseProjection (k := k) p ≫ (relativeOverBaseIso (k := k) (SchemeForms.regularAlgebras p)).hom

end
end BinomialPowerSums.UniversalExterior
