import BinomialPowerSums.HypercohomologyDelay
import BinomialPowerSums.HypercohomologyBoundary
import BinomialPowerSums.IteratedDegreeDelayMap

/-! # Naturality of the degree correction for signed delays

Cochain maps induce commutative squares between the cohomology of a
delayed complex in degree q and the cohomology in the original degree
q-w. This includes maps to individual direct summands.
-/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory UniversalExterior
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev I := DerivedCategory.Plus.ι (C := C)
private abbrev L := nonnegativeQ C
private abbrev Q := DerivedCategory.Q (C := C)

variable {A B : CochainComplex C ℕ}

private theorem realization (X : CochainComplex C ℕ) (w : ℕ) :
    I.map (delayLocalizationIso X w).hom =
      (I.commShiftIso (w:ℤ)).hom.app (L.obj (iteratedDelay X w)) ≫
      (realizationIso (iteratedDelay X w)).hom⟦(w:ℤ)⟧' ≫
      (Q.commShiftIso (w:ℤ)).inv.app ((iteratedDelay X w).extend emb) ≫
      Q.map (shiftIteratedDelayIso X w).hom ≫ (realizationIso X).inv := by
  rw [delayLocalizationIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

theorem delayLocalizationIso_naturality (g : A ⟶ B) (w : ℕ) :
    (L.map (iteratedDelayMap g w))⟦(w:ℤ)⟧' ≫ (delayLocalizationIso B w).hom =
      (delayLocalizationIso A w).hom ≫ L.map g := by
  apply I.map_injective
  rw [I.map_comp, I.map_comp, realization, realization,
    Functor.commShiftIso_hom_naturality_assoc, ← Functor.map_comp_assoc,
    realizationIso_hom_naturality, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_inv_naturality_assoc, ← Q.map_comp_assoc,
    iteratedDelayMap_natural, Q.map_comp, Category.assoc, realizationIso_inv_naturality]
  simp only [Category.assoc]

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

theorem delayGroupIso_naturality (g : A ⟶ B) (w : ℕ) (q r : ℤ) (h : (w:ℤ) + r = q) :
    (derivedGroup F q).map (iteratedDelayMap g w) ≫ (delayGroupIso F B w q r h).hom =
      (delayGroupIso F A w q r h).hom ≫ (derivedGroup F r).map g := by
  let R := F.rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor D r
  let e := (DerivedCategory.Plus.homologyFunctor D 0).shiftIso (w:ℤ) r q h
  let f := L.map (iteratedDelayMap g w)
  let z (X : CochainComplex C ℕ) :=
    (derivedShiftIso F (L.obj (iteratedDelay X w)) (w:ℤ)).hom ≫ R.map (delayLocalizationIso X w).hom
  have hz : (R.map f)⟦(w:ℤ)⟧' ≫ z B = z A ≫ R.map (L.map g) := by
    unfold z
    rw [← Category.assoc, derivedShiftIso_naturality F, Category.assoc, ← R.map_comp]
    unfold f
    rw [delayLocalizationIso_naturality, R.map_comp, Category.assoc]
  change (DerivedCategory.Plus.homologyFunctor D q).map (R.map f) ≫ e.inv.app _ ≫ H.map (z B) =
    (e.inv.app _ ≫ H.map (z A)) ≫ H.map (R.map (L.map g))
  have he : (DerivedCategory.Plus.homologyFunctor D q).map (R.map f) ≫ e.inv.app _ =
      e.inv.app _ ≫ H.map ((R.map f)⟦(w:ℤ)⟧') := e.inv.naturality (R.map f)
  rw [← Category.assoc, he, Category.assoc, ← H.map_comp, hz, H.map_comp, Category.assoc]

end
end BinomialPowerSums.HypercohomologyExact
