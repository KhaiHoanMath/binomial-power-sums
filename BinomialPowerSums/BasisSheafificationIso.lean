import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Comparing sheafification on a basis

An isomorphism between the restrictions of a presheaf and a sheaf to a
topological basis induces an isomorphism from the sheafification of that
presheaf to the sheaf. The construction gives its value after the unit of
sheafification on each basic open. -/

namespace BinomialPowerSums.BasisSheafification
open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable (hU : Opens.IsBasis (Set.range U))
local notation "J" => Opens.grothendieckTopology X
variable (P : X.Presheaf (ModuleCat.{u} K)) (F : X.Sheaf (ModuleCat.{u} K))
variable (e : (inducedFunctor U).op ⋙ P ≅ (inducedFunctor U).op ⋙ F.obj)

private def extendBasis := TopCat.Sheaf.restrictHomEquivHom P F hU e.hom

/-- The map induced by a basiswise isomorphism, via the universal property of sheafification. -/
def liftBasis : (presheafToSheaf J _).obj P ⟶ F :=
  ⟨sheafifyLift J (extendBasis U hU P F e) F.property⟩

theorem liftBasis_at (i : ι) :
    (toSheafify J P).app (op (U i)) ≫ (liftBasis U hU P F e).hom.app (op (U i)) = e.hom.app (op i) := by
  have h := congrArg (fun a => a.app (op (U i)))
    (toSheafify_sheafifyLift J (extendBasis U hU P F e) F.property)
  exact h.trans (TopCat.Sheaf.extend_hom_app P F hU e.hom i)

private def descendBasis : F ⟶ (presheafToSheaf J _).obj P :=
  ⟨TopCat.Sheaf.restrictHomEquivHom F.obj ((presheafToSheaf J _).obj P) hU
    (e.inv ≫ Functor.whiskerLeft (inducedFunctor U).op (toSheafify J P))⟩

private theorem descendBasis_at (i : ι) :
    (descendBasis U hU P F e).hom.app (op (U i)) =
      e.inv.app (op i) ≫ (toSheafify J P).app (op (U i)) :=
  TopCat.Sheaf.extend_hom_app _ _ hU _ i

/-- Two sheaf models that identify on a basis identify canonically on every open. -/
def iso : (presheafToSheaf J _).obj P ≅ F where
  hom := liftBasis U hU P F e
  inv := descendBasis U hU P F e
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ ((presheafToSheaf J _).obj P).property
    apply TopCat.Sheaf.hom_ext P ((presheafToSheaf J _).obj P) hU
    intro i
    change (toSheafify J P).app _ ≫ ((liftBasis U hU P F e).hom.app _ ≫
      (descendBasis U hU P F e).hom.app _) = _ ≫ 𝟙 _
    rw [← Category.assoc, liftBasis_at, descendBasis_at, ← Category.assoc]
    simp
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply TopCat.Sheaf.hom_ext F.obj F hU
    intro i
    change (descendBasis U hU P F e).hom.app (op (U i)) ≫ (liftBasis U hU P F e).hom.app _ = 𝟙 _
    rw [descendBasis_at, Category.assoc, liftBasis_at]
    exact e.inv_hom_id_app _

end
end BinomialPowerSums.BasisSheafification
