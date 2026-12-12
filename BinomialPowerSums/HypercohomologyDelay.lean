import BinomialPowerSums.HypercohomologyExact
import BinomialPowerSums.IteratedDegreeDelay

/-! # Hypercohomology of signed right shifts

The unit of a total right derived functor is invertible on complexes of
injectives, and the class of bounded-below complexes of injectives is
stable under shifts. Thus shifting a complex shifts its hypercohomology,
with the expected correction for the initial zero degrees.
-/

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits UniversalExterior
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
set_option backward.isDefEq.respectTransparency false

variable (F : C ⥤ D) [F.Additive]

private abbrev injLocalization (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

private abbrev injImage :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh

private def derivedUnitIso (I : HomotopyCategory.Plus (InjectiveObject C)) :
    (injImage F).obj I ≅ F.rightDerivedFunctorPlus.obj ((injLocalization C).obj I) :=
  asIso (F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))

/-- Compute the shifted object using a shifted injective resolution. -/
def derivedShiftIso (X : DerivedCategory.Plus C) (n : ℤ) :
    (F.rightDerivedFunctorPlus.obj X)⟦n⟧ ≅ F.rightDerivedFunctorPlus.obj (X⟦n⟧) := by
  let L := injLocalization C
  let I := L.objPreimage X
  let e : L.obj I ≅ X := L.objObjPreimageIso X
  let R := F.rightDerivedFunctorPlus
  exact (shiftFunctor _ n).mapIso ((derivedUnitIso F I ≪≫ R.mapIso e).symm) ≪≫
    (((injImage F).commShiftIso n).app I).symm ≪≫ derivedUnitIso F (I⟦n⟧) ≪≫
    R.mapIso ((L.commShiftIso n).app I ≪≫ (shiftFunctor _ n).mapIso e)


private theorem unit_naturality {I J : HomotopyCategory.Plus (InjectiveObject C)}
    (f : I ⟶ J) :
    (injImage F).map f ≫ (derivedUnitIso F J).hom =
      (derivedUnitIso F I).hom ≫ F.rightDerivedFunctorPlus.map ((injLocalization C).map f) :=
  F.rightDerivedFunctorPlusUnit.naturality ((InjectiveObject.ι C).mapHomotopyCategoryPlus.map f)

/-- Naturality of the identification with the shifted derived functor. -/
theorem derivedShiftIso_naturality {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    (F.rightDerivedFunctorPlus.map f)⟦n⟧' ≫ (derivedShiftIso F Y n).hom =
      (derivedShiftIso F X n).hom ≫ F.rightDerivedFunctorPlus.map (f⟦n⟧') := by
  let L := injLocalization C
  let M := injImage F
  let I := L.objPreimage X
  let J := L.objPreimage Y
  let a : L.obj I ≅ X := L.objObjPreimageIso X
  let b : L.obj J ≅ Y := L.objObjPreimageIso Y
  let R := F.rightDerivedFunctorPlus
  have : L.Full := inj_full
  let g : I ⟶ J := L.preimage (a.hom ≫ f ≫ b.inv)
  have h : L.map g ≫ b.hom = a.hom ≫ f := by
    dsimp only [g]
    rw [L.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let s := shiftFunctor (DerivedCategory.Plus C) n
  let t := shiftFunctor (DerivedCategory.Plus D) n
  let A := derivedUnitIso F I ≪≫ R.mapIso a
  let B := derivedUnitIso F J ≪≫ R.mapIso b
  have ha : M.map g ≫ B.hom = A.hom ≫ R.map f := by
    dsimp only [A, B, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc (M.map g), unit_naturality, Category.assoc, Category.assoc,
      ← R.map_comp, ← R.map_comp, h]
  have h₀ : R.map f ≫ B.inv = A.inv ≫ M.map g := by
    apply (cancel_epi A.hom).mp
    rw [← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  let a' := (L.commShiftIso n).app I ≪≫ s.mapIso a
  let b' := (L.commShiftIso n).app J ≪≫ s.mapIso b
  have h₁ : L.map (g⟦n⟧') ≫ b'.hom = a'.hom ≫ s.map f := by
    dsimp only [a', b', Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    rw [← Category.assoc, Functor.commShiftIso_hom_naturality, Category.assoc, Category.assoc,
      ← s.map_comp, ← s.map_comp, h]
  change t.map (R.map f) ≫ t.map B.inv ≫ (M.commShiftIso n).inv.app J ≫
    (derivedUnitIso F (J⟦n⟧)).hom ≫ R.map b'.hom =
    (t.map A.inv ≫ (M.commShiftIso n).inv.app I ≫
      (derivedUnitIso F (I⟦n⟧)).hom ≫ R.map a'.hom) ≫ R.map (s.map f)
  rw [← t.map_comp_assoc, h₀, t.map_comp, Category.assoc, ← Category.assoc (t.map (M.map g)),
    Functor.commShiftIso_inv_naturality, Category.assoc,
    ← Category.assoc (M.map (g⟦n⟧')), unit_naturality, Category.assoc,
    ← R.map_comp, h₁, R.map_comp]
  simp only [Category.assoc]

/-- The delay has degree w and changes the cochain differential by (-1)^w. -/
def delayLocalizationIso (G : CochainComplex C ℕ) (w : ℕ) :
    ((nonnegativeQ C).obj (iteratedDelay G w))⟦(w:ℤ)⟧ ≅ (nonnegativeQ C).obj G := by
  let I := DerivedCategory.Plus.ι (C := C)
  let Q := DerivedCategory.Q (C := C)
  exact I.preimageIso ((I.commShiftIso (w:ℤ)).app _ ≪≫
    (shiftFunctor _ (w:ℤ)).mapIso (realizationIso (iteratedDelay G w)) ≪≫
    ((Q.commShiftIso (w:ℤ)).app _).symm ≪≫ Q.mapIso (shiftIteratedDelayIso G w) ≪≫
    (realizationIso G).symm)

/-- The shift formula, allowing an arbitrary choice of the cohomology
degree and its translated index. -/
def delayGroupIso (G : CochainComplex C ℕ) (w : ℕ) (q r : ℤ) (h : (w:ℤ) + r = q) :
    (derivedGroup F q).obj (iteratedDelay G w) ≅ (derivedGroup F r).obj G :=
  (((DerivedCategory.Plus.homologyFunctor D 0).shiftIso (w:ℤ) r q h).app _).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor D r).mapIso
      (derivedShiftIso F _ (w:ℤ) ≪≫ F.rightDerivedFunctorPlus.mapIso (delayLocalizationIso G w))

end
end BinomialPowerSums.HypercohomologyExact
