import BinomialPowerSums.ComparisonPositiveCoordinates
import BinomialPowerSums.ComparisonPositivePole
import BinomialPowerSums.SmoothParameterLift

/-! # The geometric pole obstruction on every standard smooth chart

Subtracting a vertical derivation lets us fix the free coordinates.
The Jacobian estimate then supplies a growth lift without any extra
condition on a standard smooth algebra. In particular, the remaining
upper bound is a statement about the integral complexity of closed
forms and their classes in algebraic de Rham cohomology.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra AffineRegular ParameterCotangent
open PeriodSubquotient VectorSheafScalars FaceStratumCech
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius
open DifferentialBound DifferentialEquation HarmonicPeriods SeedSharp SeedPropagation Filter
open scoped Classical
attribute [local instance] baseAlgebra

variable [Algebra.IsStandardSmooth K A]

/-- A lift fixing the free variables of a submersive presentation. -/
theorem standard_growth_lift (A : Type) [CommRing A] [Algebra K A]
    [Algebra.IsStandardSmooth K A] :
    ∃ (P : Derivation ℤ A A) (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′),
      GrowthLift P hP := by
  obtain ⟨ι,σ,hσ,hι,⟨Q⟩⟩ := (inferInstance : Algebra.IsStandardSmooth K A).out
  let := Fintype.ofFinite σ
  obtain ⟨P,hP⟩ := SmoothParameterLift.exists_derivation K A
  let l := Q.basisKaehler.constr A (fun i => P (Q.val i.val))
  let v := l.compDer (D K A)
  let L := P - v.restrictScalars ℤ
  have hL (r : K) : L (algebraMap K A r) = algebraMap K A r′ := by
    change P _ - v _ = _
    rw [hP,Derivation.map_algebraMap,sub_zero]
  have hf (j : ι) (hj : j ∉ Set.range Q.map) : L (Q.val j) = 0 := by
    change P _ - l (D K A (Q.val j)) = 0
    rw [← Q.basisKaehler_apply ⟨j,hj⟩]
    unfold l
    rw [Module.Basis.constr_basis]
    exact sub_self _
  refine ⟨L,hL,moderate_chart L hL Q hf,?_⟩
  apply top_unique
  rw [← Q.basisKaehler.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨Q.val i,hf i i.2,(Q.basisKaehler_apply i).symm⟩

theorem standard_smooth (A : Type) [CommRing A] [Algebra K A] [Algebra.IsStandardSmooth K A] :
    Smooth (structureMap A) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

attribute [local instance] standard_smooth

variable {r μ k : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 2 ≤ r)
  (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

theorem standard_pole_growth
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ))) :
    PoleGrowth A k (r-2) := by
  obtain ⟨L,hL,h⟩ := standard_growth_lift A
  exact seed_pole_growth L hL hr hu hμ hM hl h hsub

theorem standard_degree_of_pole_bound (hb : PoleBound A k)
    (hsub : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (k+1 : ℕ))) : r-2 ≤ k+1 :=
  (standard_pole_growth hr hu hμ hM hl hsub).le hb

end
end BinomialPowerSums.AffineComparison
