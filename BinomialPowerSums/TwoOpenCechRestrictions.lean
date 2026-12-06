import BinomialPowerSums.TwoOpenCechNaturality
import BinomialPowerSums.CechCoconeAugmentation

/-! # The restriction maps on the ordinary Čech model

For an injective resolution the map from the Čech model to sections on the
union carries the first-column projection to ordinary restriction.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace CochainComplex
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private theorem augmentation_injectiveCechIso (W : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)
    (hW : ∀ n, Injective (W.obj.X n)) :
    DerivedCategory.Q.map (CechConeComparison.augmentation (unionSectionSequence W U V)) ≫
      (injectiveCechIso W U V hW).hom = 𝟙 _ := by
  let S := unionSectionSequence W U V
  let Q := DerivedCategory.Q (C := ModuleCat.{u} K)
  let L := CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} K) ℤ) (-1 : ℤ) ⋙ Q
  let η := shiftFunctorCompIsoId (CochainComplex (ModuleCat.{u} K) ℤ) (1 : ℤ) (-1) (by decide)
  let r := mappingCone.rotateHomotopyEquiv S.f
  have hA : Q.map (CechConeComparison.augmentation S) =
      (Q.mapIso (η.app S.X₁)).inv ≫ L.map r.hom ≫ L.map (CechConeComparison.toCone S) := by
    change Q.map (η.inv.app S.X₁ ≫ (r.hom ≫ CechConeComparison.toCone S)⟦(-1 : ℤ)⟧') = _
    simp only [Functor.map_comp, Functor.comp_map, Functor.mapIso_inv, Iso.app_inv]
  have hrot : L.map r.hom ≫ L.map (CechConeComparison.toShift S) = 𝟙 _ := by
    have h := DerivedCategory.Q_map_eq_of_homotopy (r.homotopyHomInvId.shift (-1))
    simpa only [Functor.map_comp,Functor.map_id] using h
  have hu : IsIso (L.map (CechConeComparison.toCone S)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((CochainComplex.quasiIso_shift_iff _ _).mpr (CechConeComparison.quasiIso_toCone S (unionSectionSequence_shortExact W U V hW)))
  change Q.map (CechConeComparison.augmentation S) ≫ inv (L.map (CechConeComparison.toCone S)) ≫
    L.map (CechConeComparison.toShift S) ≫ (Q.mapIso (η.app S.X₁)).hom = _
  rw [hA]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc (L.map r.hom), hrot, Category.id_comp, Iso.inv_hom_id]

/-- The comparison with sections of an injective resolution carries the
ordinary first-column projection to the two restrictions from the union. -/
theorem injectiveCechIso_restrictions (W : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)
    (hW : ∀ n, Injective (W.obj.X n)) :
    (injectiveCechIso W U V hW).hom ≫ DerivedCategory.Q.map (unionSectionSequence W U V).f =
      DerivedCategory.Q.map (mappingCocone.fst (unionSectionSequence W U V).g) := by
  let S := unionSectionSequence W U V
  have : IsIso (DerivedCategory.Q.map (CechConeComparison.augmentation S)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (CechConeComparison.quasiIso_augmentation S
      (unionSectionSequence_shortExact W U V hW))
  apply (cancel_epi (DerivedCategory.Q.map (CechConeComparison.augmentation S))).mp
  rw [← Category.assoc, augmentation_injectiveCechIso, Category.id_comp, ← Functor.map_comp,
    CechConeComparison.augmentation_fst]

end
end BinomialPowerSums.OpenHypercohomology
