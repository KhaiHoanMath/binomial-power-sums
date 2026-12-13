import BinomialPowerSums.AffineHypercohomologyZero
import BinomialPowerSums.VectorSheafCycleClasses
import BinomialPowerSums.HypercohomologyBoundary

/-! # Evaluating classes of degree zero

In a nonnegative complex of sheaves, degree-zero hypercohomology is
naturally the space of closed global sections. We record both directions
of this identification, including functoriality on representatives.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AffineRegular
open UniversalExterior DerivedOpenDirectImage Opposite
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K A : Type u} [Field K] [CommRing A] (C : CochainComplex (VectorSheaf K A) ℕ)
  {D : CochainComplex (VectorSheaf K A) ℕ}

private abbrev T (A : Type u) [CommRing A] := PrimeSpectrum.Top A

/-- Naturality of classes represented by global cycles. -/
theorem cycleClassMap_natural (q : ℕ) (f : C ⟶ D)
    (x : (globalComplex C).cycles q) (y : (globalComplex D).cycles q)
    (h : ((f.f q).hom.app (op ⊤)) ((globalComplex C).iCycles q x) = (globalComplex D).iCycles q y) :
    (hyperFunctor K (T A) q).map f (cycleClassMap C q x) = cycleClassMap D q y := by
  let R := (restrictVectorSheaves K K (T A)).mapHomologicalComplex (.up ℕ)
  let e := hypercohomologyRestriction K K (T A) q
  apply (ModuleCat.mono_iff_injective (e.hom.app D)).mp inferInstance
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality f))
    (cycleClassMap C q x)).trans
      (restrictHyperIso_cycleClassMap K C D q (R.map f) x y h)

/-- Every class in degree zero has a unique global cycle representative. -/
def cycleClassZeroIso : (globalComplex C).cycles 0 ≅ hypercohomology C 0 := by
  have := isIso_comparisonOnCohomology_zero C
  have : IsIso (cycleClassMap C 0) := by
    unfold cycleClassMap
    infer_instance
  exact asIso (cycleClassMap C 0)

/-- The regular section representing a class of degree zero. -/
def valueZero : hypercohomology C 0 ⟶ (globalComplex C).X 0 :=
  (cycleClassZeroIso C).inv ≫ (globalComplex C).iCycles 0

theorem valueZero_injective : Function.Injective (valueZero C) :=
  (ModuleCat.mono_iff_injective (valueZero C)).mp (by unfold valueZero; infer_instance)

/-- A closed section determines a unique class with that value. -/
theorem exists_valueZero (x : (globalComplex C).X 0)
    (hx : (globalComplex C).d 0 1 x = 0) : ∃ a, valueZero C a = x := by
  let Y := globalComplex C
  let S := Y.sc' 0 0 1
  let e := Y.cyclesIsoSc' 0 0 1 (by simp) (by simp)
  let y : LinearMap.ker S.g.hom := ⟨x,hx⟩
  refine ⟨(S.moduleCatCyclesIso.inv ≫ e.inv ≫ (cycleClassZeroIso C).hom) y, ?_⟩
  have h : (S.moduleCatCyclesIso.inv ≫ e.inv ≫ (cycleClassZeroIso C).hom) ≫ valueZero C =
      S.moduleCatLeftHomologyData.i := by
    simp only [valueZero, Category.assoc, Iso.hom_inv_id_assoc, e, Y,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles]
    exact S.moduleCatCyclesIso_inv_iCycles
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y

theorem valueZero_natural (f : C ⟶ D) (x : hypercohomology C 0) :
    valueZero D ((hyperFunctor K (T A) 0).map f x) = (f.f 0).hom.app (op ⊤) (valueZero C x) := by
  let g := ((globalSectionsFunctor K A).mapHomologicalComplex (.up ℕ)).map f
  let v := (cycleClassZeroIso C).inv x
  let w := HomologicalComplex.cyclesMap g 0 v
  have hw : (f.f 0).hom.app (op ⊤) (valueZero C x) = (globalComplex D).iCycles 0 w :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i g 0).symm) v
  have h := cycleClassMap_natural C 0 f v w hw
  change (hyperFunctor K (T A) 0).map f ((cycleClassZeroIso C).hom ((cycleClassZeroIso C).inv x)) =
    (cycleClassZeroIso D).hom w at h
  rw [Iso.inv_hom_id_apply] at h
  rw [hw, h]
  change (globalComplex D).iCycles 0 ((cycleClassZeroIso D).inv ((cycleClassZeroIso D).hom w)) = _
  rw [Iso.hom_inv_id_apply]

end
end BinomialPowerSums.VectorSheafScalars

namespace BinomialPowerSums.HypercohomologyExact
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (q : ℤ) {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact)

/-- A class lifting to a class in the middle complex has zero boundary. -/
theorem map_g_boundary (e : (S.X₁.extend ComplexShape.embeddingUpNat)⟦(1 : ℤ)⟧ ≅
    S.X₃.extend ComplexShape.embeddingUpNat) :
    (derivedGroup F q).map S.g ≫ boundary F q hS e = 0 := by
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q
  have : H.IsHomological := isHomological F q
  have h : (nonnegativeQ C).map S.g ≫ connectingδ hS = 0 :=
    comp_distTriang_mor_zero₂₃ _ (distinguished hS)
  change H.map ((nonnegativeQ C).map S.g) ≫ H.map (connectingδ hS) ≫ H.map (identifyShift e).hom = _
  rw [← Category.assoc, ← H.map_comp, h, H.map_zero, zero_comp]

end BinomialPowerSums.HypercohomologyExact
