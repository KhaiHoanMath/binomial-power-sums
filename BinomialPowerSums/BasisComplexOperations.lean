import BinomialPowerSums.BasisComplexIso
import BinomialPowerSums.IteratedDegreeDelay
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Sheafification and signed shifts

An additive functor takes the right shift of a nonnegative complex to the
right shift of its image. Applied to sheafification this allows a complex
of residue forms to be shifted before or after passing to sheaves.
-/

namespace BinomialPowerSums.BasisSheafification
open CategoryTheory Limits Opposite TopologicalSpace UniversalExterior
open scoped ZeroObject
noncomputable section
set_option backward.isDefEq.respectTransparency false

section Delay
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    {A : CochainComplex C ℕ} {B : CochainComplex D ℕ}
    (e : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A ≅ B)

private def delayTerm : ∀ n,
    F.obj ((degreeDelay A).X n) ≅ (degreeDelay B).X n
  | 0 => (F.map_isZero (isZero_zero _)).iso (isZero_zero _)
  | q+1 => HomologicalComplex.eval _ _ q |>.mapIso e

/-- Extend an isomorphism of complexes across one initial zero term. -/
def mapDelayIso :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (degreeDelay A) ≅ degreeDelay B := by
  refine HomologicalComplex.Hom.isoOfComponents (delayTerm F e) ?_
  rintro n j rfl
  cases n with
  | zero => exact (F.map_isZero (isZero_zero _)).eq_of_src _ _
  | succ q =>
    change (delayTerm F e (q+1)).hom ≫ (degreeDelay B).d (q+1) (q+2) =
      F.map ((degreeDelay A).d (q+1) (q+2)) ≫ (delayTerm F e (q+2)).hom
    rw [degreeDelay_succ_d B q, degreeDelay_succ_d A q,
      F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg (e.hom.comm q (q+1))

/-- Every additive functor commutes with the signed shift by any number
of places, allowing a chosen comparison on the unshifted complexes. -/
def mapIteratedDelayIso (w : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (iteratedDelay A w) ≅ iteratedDelay B w := by
  induction w generalizing A B with
  | zero => exact e
  | succ w ih => exact ih (mapDelayIso F e)

end Delay

universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
private abbrev sheafifyComplex := (presheafToSheaf (Opens.grothendieckTopology X)
  (ModuleCat.{u} K)).mapHomologicalComplex (ComplexShape.up ℕ)

/-- Sheafification commutes with the shift used for residue complexes. -/
def sheafifyDelayIso (C : CochainComplex (X.Presheaf (ModuleCat.{u} K)) ℕ) (w : ℕ) :
    sheafifyComplex.obj (iteratedDelay C w) ≅ iteratedDelay (sheafifyComplex.obj C) w :=
  mapIteratedDelayIso (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K))
    (Iso.refl _) w

/-- Sheafification commutes with finite products of complexes. -/
def sheafifyProductIso {ι : Type u} [Finite ι] (C : ι → CochainComplex (X.Presheaf (ModuleCat.{u} K)) ℕ) :
    sheafifyComplex.obj (∏ᶜ C) ≅ ∏ᶜ (fun i => sheafifyComplex.obj (C i)) :=
  PreservesProduct.iso sheafifyComplex C

end
end BinomialPowerSums.BasisSheafification
