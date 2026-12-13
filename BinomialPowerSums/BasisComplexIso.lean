import BinomialPowerSums.BasisExactSheafification
import Mathlib.Algebra.Homology.Additive

/-! # Sheafifying comparison isomorphisms of complexes on a basis

A termwise comparison natural on a topological basis and commuting there
with the two differentials gives an isomorphism of the sheaf complexes.
Its composite with the unit can still be read off on each basic open.
-/

namespace BinomialPowerSums.BasisSheafification
open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (hU : Opens.IsBasis (Set.range U))
    (C : CochainComplex (X.Presheaf (ModuleCat.{u} K)) ℕ)
    (D : CochainComplex (X.Sheaf (ModuleCat.{u} K)) ℕ)
    (e : ∀ n, (inducedFunctor U).op ⋙ C.X n ≅ (inducedFunctor U).op ⋙ (D.X n).obj)
    (h : ∀ i : ι, ∀ n, (e n).hom.app (op i) ≫ (D.d n (n+1)).hom.app (op (U i)) =
      (C.d n (n+1)).app (op (U i)) ≫ (e (n+1)).hom.app (op i))
local notation "J" => Opens.grothendieckTopology X
set_option backward.isDefEq.respectTransparency false

/-- Compare complexes of sheaves by comparing the original presheaves
with the target sheaves on a basis. -/
def complexIso :
    ((presheafToSheaf J (ModuleCat.{u} K)).mapHomologicalComplex (ComplexShape.up ℕ)).obj C ≅ D := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => iso U hU (C.X n) (D.X n) (e n)) ?_
  rintro n j rfl
  exact liftBasis_comm U hU _ _ (e n) (e (n+1)) _ _ (fun i => h i n)

/-- On each basis open the comparison acts on original representatives
by the given termwise isomorphism. -/
theorem complexIso_hom_at (i : ι) (n : ℕ) :
    (toSheafify J (C.X n)).app (op (U i)) ≫
      ((complexIso U hU C D e h).hom.f n).hom.app (op (U i)) = (e n).hom.app (op i) :=
  liftBasis_at U hU _ _ (e n) i

end
end BinomialPowerSums.BasisSheafification
