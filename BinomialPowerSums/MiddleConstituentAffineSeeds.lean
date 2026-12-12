import BinomialPowerSums.MiddleConstituentAffine
import BinomialPowerSums.MiddleConstituentClosed

/-! # Degree-zero exclusion on smooth reduced affine varieties

For the two seed families at every exponent at least three,
no least scalar equation occurs as a differential subquotient
of degree-zero de Rham hypercohomology on any such variety.
-/
namespace BinomialPowerSums.AffineZeroEvaluation
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient CentralBinomialGeometry DifferentialBound
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable (L : Type) [CommRing L] [Algebra K L] [IsReduced L]
  [Smooth (Spec.map (CommRingCat.ofHom (algebraMap K L)))]

/-- Finiteness in degree zero via closed points on irreducible components. -/
theorem finite_hypercohomology_zero :
    FiniteDimensional K (DivisorialLog.hypercohomology (sheafDeRhamComplex
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) 0) := by
  obtain ⟨A,_,_,_,_,p,hp,hi⟩ := exists_evaluation L
  exact finite_of_closed p hi fun y => ⟨_,hp y⟩

/-- In particular, a smooth reduced affine realization of a least
operator for either family with exponent at least three must have
positive cohomological degree. -/
theorem higher_seeds_exclude_affine_degree_zero {r : ℕ} (hr : 3 ≤ r)
    {u : ℕ → ℚ} (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (Spec.map (CommRingCat.ofHom (algebraMap K L))) 0) := by
  have := finite_hypercohomology_zero L
  exact higher_seeds_exclude_degree_zero_of_charts hr hu hμ hM hl _ (detected L)

section Restrictions
variable {ι : Type} [Finite ι] (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
  [∀ i, IsReduced (A i)] [∀ i, Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (A i))))]
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]
private abbrev chart (i : ι) := Spec.map (CommRingCat.ofHom (algebraMap K (A i)))
private abbrev zeroGroup {Y : Scheme.{0}} (q : Y ⟶ Spec (.of K)) :=
  DivisorialLog.hypercohomology (sheafDeRhamComplex q) 0

/-- The remaining descent input for a finite affine cover can be stated
entirely in terms of cohomological restrictions. No finiteness,
differential identity or algebraicity hypothesis is needed. -/
theorem higher_seeds_exclude_degree_zero_of_restrictions
    (res : ∀ i, zeroGroup p →ₗ[K] zeroGroup (chart A i))
    (hor : ∀ i, (gaussManinConnection p 0).Horizontal
      (gaussManinConnection (chart A i) 0) (res i))
    (joint : ∀ x, (∀ i, res i x = 0) → x = 0)
    {r : ℕ} (hr : 3 ≤ r) {u : ℕ → ℚ}
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} : Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p 0) := by
  have fin (i : ι) : FiniteDimensional K (zeroGroup (chart A i)) :=
    finite_hypercohomology_zero (A i)
  have hinj : Function.Injective (LinearMap.pi res) :=
    (injective_iff_map_eq_zero _).mpr fun x h => joint x (fun i => congrFun h i)
  have : FiniteDimensional K (zeroGroup p) := FiniteDimensional.of_injective _ hinj
  apply higher_seeds_exclude_degree_zero_of_charts hr hu hμ hM hl
  intro x hx
  obtain ⟨i,hi⟩ := not_forall.mp (mt (joint x) hx)
  obtain ⟨B,_,_,_,_,f,hf,hne⟩ := detected (A i) (res i x) hi
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,f.comp (res i),?_,hne⟩
  intro y
  exact (hf (res i y)).trans (congrArg (fun b => f b • KaehlerDifferential.D ℤ B (algebraMap K B RatFunc.X))
    (hor i y).symm)

end Restrictions
end
end BinomialPowerSums.AffineZeroEvaluation
