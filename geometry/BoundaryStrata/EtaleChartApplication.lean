import BoundaryStrata.GeometricOperator
import BoundaryStrata.EtaleCoframe
import BoundaryStrata.PeriodReduction
import BinomialPowerSums.CartierCrossingComparison
import BinomialPowerSums.CartierFrameFromAmbient

/-! # Logarithmic comparison on the resolved period strata

The product of the actual component equations cuts out the punctured chart.
Its logarithmic and ordinary de Rham complexes have the same cohomology in
every degree. The final statements apply this construction to the very
blocks furnished by each of the two recurrence reductions. -/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme} {ι : Type}
namespace SncChartAt
variable {f : X ⟶ Spec (.of k)} {D : ι → X.IdealSheafData} {x : X} (C : SncChartAt f D x)

abbrev Ring := Γ((C.ambient.1 : Scheme), C.U.1)
local instance : Algebra k C.Ring := C.algebra
abbrev Active := {i : ι // C.center ∈ ((D i).comap C.ambient.1.ι).support}

def parameters (i : C.Active) : C.Ring := C.coords (C.normal i)

def indices : List C.Active := by
  let := Fintype.ofInjective C.normal C.normal.injective
  exact Finset.univ.toList

theorem indices_nodup : C.indices.Nodup := Finset.nodup_toList _
theorem indices_all (i : C.Active) : i ∈ C.indices := by
  unfold indices
  simp

def product : C.Ring := (C.indices.map C.parameters).prod
abbrev Punctured := Localization.Away C.product

local instance : IsLocalization.Away (C.indices.map C.parameters).prod C.Punctured := by
  change IsLocalization.Away C.product (Localization.Away C.product)
  infer_instance

def cotangent : Module.Basis (Fin C.dim) C.Ring Ω[C.Ring⁄k] := C.exactCoframe.choose

theorem cotangent_coord (i : Fin C.dim) : C.cotangent i = KaehlerDifferential.D k C.Ring (C.coords i) :=
  C.exactCoframe.choose_spec i

private theorem fields_commute (i j : Fin C.dim) :
    Function.Commute (frameDerivative C.cotangent i) (frameDerivative C.cotangent j) :=
  CartierFrameResidue.exactFrame_commutes C.cotangent C.coords C.cotangent_coord i j

abbrev units : C.Active → C.Puncturedˣ := componentUnit C.parameters C.indices C.indices_all
abbrev logarithmicBasis : Module.Basis (Fin C.dim) C.Punctured Ω[C.Punctured⁄k] :=
  CartierCrossing.logBasis C.product C.normal C.cotangent C.units

/-- The positive-degree comparison on the punctured affine chart. -/
abbrev Positive (n : ℕ) :=
  subcomplexCohom (frameExteriorD C.logarithmicBasis n) (frameExteriorD C.logarithmicBasis (n+1))
    (weightSpace (A:=C.Ring) C.units n C.dim) (weightSpace (A:=C.Ring) C.units (n+1) C.dim) ≃ₗ[k]
      FaceStratumCech.LinearCohom (frameExteriorD C.logarithmicBasis n)
        (frameExteriorD C.logarithmicBasis (n+1))

/-- The comparison of kernels in degree zero. -/
abbrev Zero :=
  (weightSpace (A:=C.Ring) C.units 0 C.dim).comap (LinearMap.ker (frameExteriorD C.logarithmicBasis 0)).subtype ≃ₗ[k]
    LinearMap.ker (frameExteriorD C.logarithmicBasis 0)

variable [CharZero k]

set_option maxHeartbeats 800000 in
def positive (n : ℕ) : C.Positive n :=
  CartierCrossing.canonicalComparison (K:=k) (A:=C.Ring) (S:=C.Punctured) C.normal C.cotangent C.parameters (fun i => C.cotangent_coord (C.normal i))
    C.fields_commute C.indices C.indices_nodup C.indices_all n

set_option maxHeartbeats 800000 in
def zero : C.Zero :=
  CartierCrossing.canonicalComparisonZero (K:=k) (A:=C.Ring) (S:=C.Punctured) C.normal C.cotangent C.parameters (fun i => C.cotangent_coord (C.normal i))
    C.fields_commute C.indices C.indices_nodup C.indices_all

end SncChartAt

/-- A single SNC affine chart simultaneously compares degree zero and every
positive degree using the same actual boundary equations. -/
structure ComparedChart (f : X ⟶ Spec (.of k)) (D : ι → X.IdealSheafData) (x : X) where
  chart : SncChartAt f D x
  zeroth : chart.Zero
  positive : ∀ n, chart.Positive n

namespace ResolvedOpen
variable [CharZero k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)
abbrev ChartAt (x : R.sequence.last) :=
  ComparedChart R.toBase (fun i : R.boundary.support.genericPoints =>
    vanishingIdeal (TopologicalSpace.Closeds.closure {(i : R.sequence.last)})) x

def comparedChart (x : R.sequence.last) : R.ChartAt x :=
  let C := Classical.choice (R.exactChart x)
  ⟨C,C.zero,C.positive⟩
end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution

namespace BinomialPowerSums.HarmonicPeriods
open AlgebraicGeometry CategoryTheory RelativeTopDeRham PeriodSubquotient FaceStratumCech
  FaceStratumDeRham SignedBlockCoordinates BoundaryResolution RelativePeriodAlgebra
  Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
variable {s q : ℕ} {u : ℕ → ℚ} {growth : ℝ}
variable (h : HasResolvedPeriodReduction s q u growth)

/-- The cleared polynomial of a selected block in the resolved period reduction. -/
abbrev selectedPole (j : Fin q) (e : (Bool × ℕ) →₀ ℕ) := clearedPole s e (h.choose_spec.choose j e)

/-- Local comparison on the same supported blocks and the same resolved faces
that appear in the given period reduction. -/
def HasLocalChartComparisons : Prop :=
  ∀ j, ∀ e ∈ (h.choose j).support,
    ∀ (v : Fin (Fintype.card (CubeIndex e)) → Option Bool) (hv : restrictPolynomial v (selectedPole h j e) ≠ 0),
    ∀ x, Nonempty ((faceModel (selectedPole h j e) v hv).ChartAt x)

theorem localChartComparisons : HasLocalChartComparisons h := fun j e _ v hv x =>
  ⟨(faceModel (selectedPole h j e) v hv).comparedChart x⟩

theorem ordinary_minimal_local_chart_comparison {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ h : HasResolvedPeriodReduction s (((s+1)+1)/2) u ((2:ℝ)^(s+1)), HasLocalChartComparisons h :=
  ⟨ordinary_minimal_resolved_period_reduction hs Q hl hm hf u hu, localChartComparisons _⟩

theorem alternating_minimal_local_chart_comparison {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ h : HasResolvedPeriodReduction s ((s+1)/2) u (((2:ℝ)^(s+1))^2), HasLocalChartComparisons h :=
  ⟨alternating_minimal_resolved_period_reduction hs Q hl hm hf u hu, localChartComparisons _⟩
end
end BinomialPowerSums.HarmonicPeriods
