import BinomialPowerSums.CechConeComparison
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-! # Restriction of the Čech comparison to the cover

The projection of the Čech complex to its first column corresponds to the
two restrictions from the union. The minus signs in the rotation of a
triangle and in the boundary of a mapping cone cancel in this comparison.
-/

namespace BinomialPowerSums.CechConeComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CochainComplex
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable (S : ShortComplex (CochainComplex C ℤ))

private abbrev shiftedAugmentation : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  (mappingCone.rotateHomotopyEquiv S.f).hom ≫ toCone S

private theorem shiftedAugmentation_projection :
    shiftedAugmentation S ≫ (mappingCone.triangle S.g).mor₃ = -S.f⟦(1 : ℤ)⟧' := by
  have h := (mappingCone.triangleMap (mappingCone.inr S.f) S.g (𝟙 _) (mappingCone.descShortComplex S)
    (by simp)).comm₃
  have h' : toCone S ≫ (mappingCone.triangle S.g).mor₃ = (mappingCone.triangle (mappingCone.inr S.f)).mor₃ := by
    simpa only [mappingCone.triangleMap_hom₁, Functor.map_id, Category.comp_id] using h.symm
  rw [shiftedAugmentation, Category.assoc, h', mappingCone.rotateHomotopyEquiv_comm₃]

/-- A chain map from the first term of a short complex to the homotopy
fibre of the second arrow. -/
def augmentation : S.X₁ ⟶ mappingCocone S.g :=
  (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by decide)).inv.app S.X₁ ≫
    (shiftedAugmentation S)⟦(-1 : ℤ)⟧'

/-- The first component of the augmentation is the original first arrow. -/
theorem augmentation_fst : augmentation S ≫ mappingCocone.fst S.g = S.f := by
  let ε := shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) 1 (by decide)
  have hs : (augmentation S)⟦(1 : ℤ)⟧' = shiftedAugmentation S ≫ ε.inv.app (mappingCone S.g) := by
    rw [augmentation, Functor.map_comp, shift_shiftFunctorCompIsoId_inv_app, shift_neg_shift']
    exact Iso.inv_hom_id_app_assoc _ _ _
  have h := (mappingCocone.rotateTriangleIso S.g).hom.comm₃
  have hp : -(mappingCocone.fst S.g)⟦(1 : ℤ)⟧' =
      ε.hom.app (mappingCone S.g) ≫ (mappingCone.triangle S.g).mor₃ := by
    change -(mappingCocone.fst S.g)⟦(1 : ℤ)⟧' ≫ (𝟙 S.X₂)⟦(1 : ℤ)⟧' =
      ε.hom.app (mappingCone S.g) ≫ (mappingCone.triangle S.g).mor₃ at h
    simpa only [Functor.map_id, Category.comp_id] using h
  apply (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_injective
  rw [Functor.map_comp, hs]
  apply neg_injective
  rw [← Preadditive.comp_neg, hp, Category.assoc, Iso.inv_hom_id_app_assoc, shiftedAugmentation_projection]

/-- A short exact sequence gives a quasi-isomorphism from its first term
to the actual cochain homotopy fibre of its second arrow. -/
theorem quasiIso_augmentation (hS : S.ShortExact) : QuasiIso (augmentation S) := by
  have : QuasiIso (toCone S) := quasiIso_toCone S hS
  have : QuasiIso (shiftedAugmentation S) := inferInstanceAs
    (QuasiIso ((mappingCone.rotateHomotopyEquiv S.f).hom ≫ toCone S))
  unfold augmentation
  infer_instance

end
end BinomialPowerSums.CechConeComparison
