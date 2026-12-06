import BinomialPowerSums.RelativeKaehlerSheaf
import BinomialPowerSums.HypercohomologyOpenRestriction

/-! # Hypercohomology classes of regular one-forms on a curve

In the two-term relative complex O → Ω¹, every regular one-form is closed.
Applying the canonical comparison gives its hypercohomology class on
each open, compatibly with restriction.
-/

namespace BinomialPowerSums.SchemeForms
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open OpenHypercohomology
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
private abbrev emb := ComplexShape.embeddingUpNat

abbrev boundedCurve : CochainComplex.Plus (OpenHypercohomology.Sheaves K (TopCat.of X)) :=
  ⟨(curveComplex p).extend emb, ⟨0, inferInstance⟩⟩

private theorem d₁_zero : (boundedCurve p).obj.d 1 2 = 0 := by
  have hd : (curveComplex p).d 1 2 = 0 := CochainComplex.of_d (curveTerm p) (curveDifferential p) 1
  change ((curveComplex p).extend emb).d 1 2 = 0
  rw [(curveComplex p).extend_d_eq emb (i' := (1 : ℤ)) (j' := (2 : ℤ)) (i := 1) (j := 2) rfl rfl, hd]
  simp only [Limits.comp_zero, Limits.zero_comp]

private abbrev formInput (U : Opens X) :
    (omegaSheaf p).obj.obj (op U) ⟶ (sectionComplex (boundedCurve p) U).X 1 :=
  (sections K (X := TopCat.of X) U).map ((curveComplex p).extendXIso emb (i := 1) rfl).inv

private theorem inputClosed (U : Opens X) : formInput p U ≫ (sectionComplex (boundedCurve p) U).d 1 2 = 0 := by
  change _ ≫ (sections K (X := TopCat.of X) U).map ((boundedCurve p).obj.d 1 2) = 0
  rw [d₁_zero, Functor.map_zero, Limits.comp_zero]

/-- The canonical class of a regular one-form in the hypercohomology of O → Ω¹. -/
def regularFormClass (U : Opens X) :
    (omegaSheaf p).obj.obj (op U) ⟶ group (boundedCurve p) U 1 :=
  closedClass (boundedCurve p) U 1 (formInput p U) (inputClosed p U)

/-- Restriction of the class equals the class of the restricted form. -/
theorem regularFormClass_restrict {U V : Opens X} (i : V ⟶ U) :
    regularFormClass p U ≫ restrict (boundedCurve p) i 1 =
      (omegaSheaf p).obj.map i.op ≫ regularFormClass p V := by
  unfold regularFormClass
  rw [closedClass_restrict]
  rw [precomp_closedClass]
  have h : (omegaSheaf p).obj.map i.op ≫ formInput p V =
      formInput p U ≫ (resC (boundedCurve p) i).f 1 :=
    ((curveComplex p).extendXIso emb (i := 1) rfl).inv.hom.naturality i.op
  congr 1
  exact h.symm

end
end BinomialPowerSums.SchemeForms
