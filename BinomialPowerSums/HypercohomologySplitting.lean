import BinomialPowerSums.HypercohomologyLeibniz
import BinomialPowerSums.DerivedBoundaryExtension

/-! # Computing a boundary by a graded splitting

For an exact extension of a complex by its signed delay, the obstruction
to a graded splitting commuting with the differential represents the
connecting endomorphism. This applies to any additive
cohomology theory obtained by taking cohomology of the total right
derived functor. -/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open DerivedBoundary UniversalExterior HomologicalComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {A B : CochainComplex C ℕ} {f : degreeDelay A ⟶ B} {g : B ⟶ A} {hfg : f ≫ g = 0}
  (hS : (ShortComplex.mk f g hfg).ShortExact)
  (s : ∀ n, A.X n ⟶ B.X n) (hs : ∀ n, s n ≫ g.f n = 𝟙 (A.X n))
  (w : A ⟶ A)
  (hd : ∀ n, s n ≫ B.d n (n+1) = A.d n (n+1) ≫ s (n+1) + w.f n ≫ f.f (n+1))

include hs hd
private abbrev emb := ComplexShape.embeddingUpNat

private def splitLift :
    GradedLift ((ShortComplex.mk f g hfg).map (emb.extendFunctor C))
      (extendMap (0 : degreeDelay A ⟶ degreeDelay A) emb) (extendMap (𝟙 A) emb)
      (extendMap w emb ≫ (shiftDelayIso A).inv) := by
  refine extendLift' f g hfg (𝟙 A) w (fun n => g.f n ≫ s n) 0 ?_ ?_ ?_
  · intro n
    have h : f.f n ≫ g.f n = 0 := congrArg (fun k => HomologicalComplex.Hom.f k n) hfg
    rw [← Category.assoc, h, zero_f_apply, zero_comp, zero_comp]
  · intro n
    rw [Category.assoc, hs, id_f]
  · intro n
    rw [Category.assoc, hd, comp_add, ← Category.assoc, g.comm, Category.assoc]

/-- Explicit formula for the connecting map associated to a graded
splitting as an endomorphism of the quotient in the derived category. -/
theorem boundaryObject_of_splitting :
    boundaryObject hS (shiftDelayIso A) = (nonnegativeQ C).map w := by
  have h := (splitLift s hs w hd (hfg := hfg)).commutator (extend_shortExact hS)
  let Q := DerivedCategory.Q (C := C)
  have hδ : DerivedCategory.triangleOfSESδ (extend_shortExact hS) =
      (show Q.obj (A.extend emb) ⟶ (Q.obj ((degreeDelay A).extend emb))⟦(1 : ℤ)⟧ from
        Q.map (extendMap w emb ≫ (shiftDelayIso A).inv) ≫
          (Q.commShiftIso (1 : ℤ)).hom.app ((degreeDelay A).extend emb)) := by
    erw [extendMap_id, DerivedCategory.Q.map_id, Category.id_comp] at h
    simp only [extendMap_zero, Functor.map_zero,
      comp_zero, zero_add] at h
    exact h
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  apply (cancel_mono (realizationIso A).hom).mp
  erw [boundaryObject_realization hS (shiftDelayIso A), realizationIso_hom_naturality w]
  change (realizationIso A).hom ≫ DerivedCategory.triangleOfSESδ (extend_shortExact hS) ≫
    (Q.commShiftIso (1 : ℤ)).inv.app ((degreeDelay A).extend emb) ≫ Q.map (shiftDelayIso A).hom =
      (realizationIso A).hom ≫ Q.map (extendMap w emb)
  rw [hδ, Category.assoc _ ((Q.commShiftIso (1 : ℤ)).hom.app _),
    Iso.hom_inv_id_app_assoc, ← Q.map_comp (extendMap w emb ≫ (shiftDelayIso A).inv),
    Category.assoc (extendMap w emb), Iso.inv_hom_id, Category.comp_id]

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C]

/-- The induced hypercohomology map is computed by the same cochain map
in every degree. -/
theorem boundary_of_splitting (F : C ⥤ D) [F.Additive] (q : ℤ) :
    boundary F q hS (shiftDelayIso A) = (derivedGroup F q).map w := by
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q
  have hb : boundary F q hS (shiftDelayIso A) =
      H.map (boundaryObject hS (shiftDelayIso A)) := (H.map_comp _ _).symm
  rw [hb, boundaryObject_of_splitting hS s hs w hd]
  rfl

end
end BinomialPowerSums.HypercohomologyExact
