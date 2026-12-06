import BinomialPowerSums.AffineRelativeSheafComplex
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.LeftExact

/-! # Comparison with derived global sections on an affine chart

For a relative de Rham complex of vector sheaves on an affine spectrum,
we form the canonical map from ordinary global sections to derived global
sections. The target is mathlib's total right derived functor of global
sections, formed using injectives in the category of all vector sheaves.

The construction specifies the comparison morphism whose invertibility
is the affine hypercohomology assertion.
-/

namespace BinomialPowerSums.AffineRegular

open AlgebraicGeometry TopologicalSpace CategoryTheory
open RelativeTopDeRham RelativePeriodAlgebra

noncomputable section
universe u
variable {A K : Type u} [CommRing A] [Field K]

/-- Sheaves of vector spaces on the Zariski spectrum of the chart. -/
abbrev VectorSheaf (K A : Type u) [Field K] [CommRing A] :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (ModuleCat.{u} K)

instance : (globalSectionsFunctor K A).Additive where
  map_add := rfl

attribute [local instance] HasDerivedCategory.standard

/-- A nonnegative complex, extended by zero to negative degrees, as an object
of the bounded-below homotopy category. -/
def boundedSectionsInput (F : CochainComplex (VectorSheaf K A) ℕ) :
    HomotopyCategory.Plus (VectorSheaf K A) :=
  (HomotopyCategory.Plus.quotient _).obj
    ⟨F.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- Termwise global sections of the bounded-below complex, viewed in the derived category. -/
def ordinarySectionsObject (F : CochainComplex (VectorSheaf K A) ℕ) :
    DerivedCategory.Plus (ModuleCat.{u} K) :=
  ((globalSectionsFunctor K A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
    (boundedSectionsInput F)

/-- Derived global sections of the same complex, in the bounded-below derived category. -/
def derivedSectionsObject (F : CochainComplex (VectorSheaf K A) ℕ) :
    DerivedCategory.Plus (ModuleCat.{u} K) :=
  (DerivedCategory.Plus.Qh ⋙ (globalSectionsFunctor K A).rightDerivedFunctorPlus).obj
    (boundedSectionsInput F)

/-- The canonical comparison from ordinary to derived global sections of the complex. -/
def derivedSectionsComparison (F : CochainComplex (VectorSheaf K A) ℕ) :
    ordinarySectionsObject F ⟶ derivedSectionsObject F :=
  (globalSectionsFunctor K A).rightDerivedFunctorPlusUnit.app (boundedSectionsInput F)

/-- Hypercohomology of a nonnegative complex of vector sheaves on the affine spectrum. -/
def hypercohomology (F : CochainComplex (VectorSheaf K A) ℕ) (q : ℤ) : ModuleCat.{u} K :=
  (DerivedCategory.homologyFunctor _ q).obj (derivedSectionsObject F).obj

/-- The map in degree `q` induced by the canonical derived-sections comparison. -/
def comparisonOnCohomology (F : CochainComplex (VectorSheaf K A) ℕ) (q : ℤ) :
    (DerivedCategory.homologyFunctor _ q).obj (ordinarySectionsObject F).obj ⟶ hypercohomology F q :=
  (DerivedCategory.homologyFunctor _ q).map (derivedSectionsComparison F).hom

/-- Bounded complex in the site of vector sheaves, before taking the homotopy quotient. -/
abbrev boundedSheafComplex (F : CochainComplex (VectorSheaf K A) ℕ) :
    CochainComplex.Plus (VectorSheaf K A) :=
  ⟨F.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

/-- Every chart complex has a genuine, nonnegative injective resolution in the
category of all vector sheaves on its spectrum. -/
theorem exists_injectiveResolution (F : CochainComplex (VectorSheaf K A) ℕ) :
    ∃ (I : CochainComplex.Plus (InjectiveObject (VectorSheaf K A))) (_ : I.obj.IsStrictlyGE 0)
      (i : boundedSheafComplex F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj I),
      CochainComplex.Plus.quasiIso _ i :=
  CochainComplex.Plus.exists_quasiIso_injective (C := VectorSheaf K A) (boundedSheafComplex F) 0

/-- The derived comparison is invertible if and only if sending a bounded-below
injective resolution to ordinary sections preserves its cohomology. -/
theorem isIso_comparison_iff_resolution (F : CochainComplex (VectorSheaf K A) ℕ)
    (I : CochainComplex.Plus (InjectiveObject (VectorSheaf K A)))
    (i : boundedSheafComplex F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj I)
    (hi : CochainComplex.Plus.quasiIso _ i) :
    IsIso (derivedSectionsComparison F) ↔ IsIso
      (((globalSectionsFunctor K A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map
        ((HomotopyCategory.Plus.quotient _).map i)) := by
  let Γ := globalSectionsFunctor K A
  let j := (HomotopyCategory.Plus.quotient _).map i
  have hq : IsIso (DerivedCategory.Plus.Qh.map j) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) j
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  have hu : IsIso (Γ.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))) :=
    inferInstance
  have h := Γ.rightDerivedFunctorPlusUnit.naturality j
  change IsIso (Γ.rightDerivedFunctorPlusUnit.app _) ↔ IsIso ((Γ.mapHomotopyCategoryPlus ⋙ _).map j)
  let t := (DerivedCategory.Plus.Qh ⋙ Γ.rightDerivedFunctorPlus).map j
  let v := (Γ.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map j
  let b := Γ.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj
    ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))
  have : IsIso t := Γ.rightDerivedFunctorPlus.map_isIso (DerivedCategory.Plus.Qh.map j)
  have : IsIso b := hu
  calc
    IsIso _ ↔ IsIso (Γ.rightDerivedFunctorPlusUnit.app (boundedSectionsInput F) ≫ t) :=
      (isIso_comp_right_iff _ t).symm
    _ ↔ IsIso (v ≫ b) := congrArg IsIso h.symm |>.to_iff
    _ ↔ IsIso v := isIso_comp_right_iff v b

variable [Algebra K A]

/-- The chart's sheaf complex with its actual spatial partials and cube faces. -/
abbrev chartSheafComplex {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) :=
  sheafComplex (fun i => fiberDerivative (polarPolynomial B) (e.symm i))
    (fun _ _ => fiber_fiber_commute _ _ _) (fun j : Fin c => e (.inr j))
    (fun j => RelativeTopDeRham.coordinate B (.inr j)) (frame_tangent_coordinate B e)

/-- The comparison in the degree of the chart's volume form. -/
def chartTopDerivedComparison {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) :=
  comparisonOnCohomology (chartSheafComplex B e) d

end
end BinomialPowerSums.AffineRegular
