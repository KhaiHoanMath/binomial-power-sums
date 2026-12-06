import BinomialPowerSums.TwoOpenVectorExact
import BinomialPowerSums.HypercohomologyOpenRestriction
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # The two-open section sequence of a complex of injectives

For a complex of injective sheaves the two restrictions and their difference
give a short exact sequence of actual section complexes. Its associated
triangle has the canonical two-open restriction maps as its first two arrows.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TopologicalSpace
open AffineCechLifting
noncomputable section
universe u
variable {X : TopCat.{u}} {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
variable (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)

private abbrev a := resC F (homOfLE le_sup_left : U ⟶ U⊔V)
private abbrev b := resC F (homOfLE le_sup_right : V ⟶ U⊔V)
private abbrev c := resC F (homOfLE inf_le_left : U⊓V ⟶ U)
private abbrev d := resC F (homOfLE inf_le_right : U⊓V ⟶ V)

/-- The two-open sequence as an actual short complex of cochain complexes. -/
def unionSectionSequence : ShortComplex (CochainComplex (ModuleCat.{u} K) ℤ) :=
  ShortComplex.mk (biprod.lift (a F U V) (b F U V)) (biprod.desc (c F U V) (-(d F U V))) (by
    rw [biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg, sub_eq_zero]
    ext n : 1
    change (F.obj.X n).obj.map _ ≫ (F.obj.X n).obj.map _ = (F.obj.X n).obj.map _ ≫ (F.obj.X n).obj.map _
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl)

/-- Evaluation in degree n gives the ordinary glued two-open section
sequence of the sheaf in degree n. -/
def unionSectionSequenceEval (n : ℤ) :
    (unionSectionSequence F U V).map (HomologicalComplex.eval _ _ n) ≅
      twoOpenSectionComplex (F.obj.X n) U V := by
  let E := HomologicalComplex.eval (ModuleCat.{u} K) (.up ℤ) n
  let : PreservesBinaryBiproduct (sectionComplex F U) (sectionComplex F V) E :=
    preservesBinaryBiproduct_of_preservesBinaryProduct E
  refine ShortComplex.isoMk (Iso.refl _) (E.mapBiprod _ _) (Iso.refl _) ?_ ?_
  · refine (Category.id_comp _).trans ?_
    exact (biprod.map_lift_mapBiprod E _ _ (a F U V) (b F U V)).symm
  · refine Eq.trans ?_ (Category.comp_id _).symm
    change (E.mapBiprod _ _).hom ≫ biprod.desc (E.map (c F U V)) (-(E.map (d F U V))) =
      E.map (biprod.desc _ _)
    rw [← Functor.map_neg]
    exact biprod.mapBiprod_hom_desc E _ _ (c F U V) (-(d F U V))

/-- Injectivity of the individual sheaves makes the entire two-open
sequence a short exact sequence of cochain complexes. -/
theorem unionSectionSequence_shortExact (hF : ∀ n, Injective (F.obj.X n)) :
    (unionSectionSequence F U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have := hF n
  exact ShortComplex.shortExact_of_iso (unionSectionSequenceEval F U V n).symm (twoOpenSection_shortExact _ U V)

/-- The triangle of the actual section complexes of a termwise injective
complex, before transport along a resolution. -/
theorem unionSectionTriangle_distinguished (hF : ∀ n, Injective (F.obj.X n)) :
    DerivedCategory.triangleOfSES (unionSectionSequence_shortExact F U V hF) ∈ distTriang (DerivedCategory (ModuleCat.{u} K)) :=
  DerivedCategory.triangleOfSES_distinguished _

end
end BinomialPowerSums.OpenHypercohomology
