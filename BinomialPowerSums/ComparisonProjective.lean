import BinomialPowerSums.ComparisonDescentCriterion
import BinomialPowerSums.GeometricDegreeFree

/-!
# Reduction of the degree obstruction to smooth projective varieties

Apply the affine descent theorem, then use a projective compactification
of the resulting integral affine chart. The geometric library constructs
the compactification and proves the hypothesis `ProjectivizesCharts`.
The estimate is needed only on smooth closed subschemes of finite
projective spaces, in strictly positive degrees below the proposed minimum.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory AlgebraicGeometry ParameterCotangent RelativePeriodAlgebra
open PeriodSubquotient MiddleDescent DifferentialBound DifferentialEquation HarmonicPeriods
open SeedPropagation SeedSharp ProjectivePolynomialChart
open GeometricObstruction.Ramified.Arithmetic
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] HasDerivedCategory.standard rationalParameter standard_smooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

variable {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V}

/-- The geometric compactification input. The dimension of the chart
need not coincide with the cohomological degree. -/
def ProjectivizesCharts : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A] [Algebra.IsStandardSmooth K A] [IsDomain A]
    (W : Type) [AddCommGroup W] [Module K W] (D : Connection K W) (q : ℕ),
    D.Simple → D.IsSubquotientOf (gaussManinConnection (AffineComparison.structureMap A) q) →
      ∃ m ≤ q, ProjectiveDegree m D

/-- A fixed degree can only drop when passing to a smooth projective model. -/
theorem descend_projective (h : ProjectivizesCharts) {d : ℕ}
    (hm : HorizontalBelow (d+1)) (hG : G.Simple) (hd : SmoothDegree d G) :
    ∃ m ≤ d, ProjectiveDegree m G := by
  obtain ⟨q,hq,A,_,_,_,_,ha⟩ := chart_of_horizontal hm (by omega) hG hd
  obtain ⟨m,hle,hp⟩ := h A V G q hG ha
  exact ⟨m,hle.trans hq,hp⟩

/-- One rational Euler curvature bound for each positive projective
cohomology group. No integral model of an open variety is required. -/
def ProjectiveCurvatureBelow (q : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of K))
    [Smooth p] (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) K),
    IsClosedImmersion i → i ≫ ProjectivePolynomialChart.structureMap (Option (Fin n)) K = p →
    CurvatureBound (gaussManinConnection p d) (d+1)

variable {r μ : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 2 ≤ r)
  (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

local notation "D₀" => scalarOperatorConnection (differentialCoefficients M)

theorem projective_lower (hb : ProjectiveCurvatureBelow (r-2))
    {d : ℕ} (hd : ProjectiveDegree d D₀) : r-2 ≤ d := by
  by_contra! h
  have hpos := MiddleDescent.positive_degree (r:=r) (by omega) hu hμ hM hl hd.smooth
  obtain ⟨X,p,hs,n,i,hi,he,hsub⟩ := hd
  exact (not_le.mpr h) (seed_smooth_lower hr hu hμ hM hl hsub (hb d hpos h X p n i hi he))

theorem sharp_of_projective (h : ProjectivizesCharts) (hm : ∀ d, HorizontalBelow d)
    (hp : ProjectiveDegreeAtMost (r-2) D₀) (hb : ProjectiveCurvatureBelow (r-2)) :
    ProjectiveDegree (r-2) D₀ ∧ IsLeast {j | SmoothDegree j D₀} (r-2) := by
  have hs : (D₀).Simple := by
    apply minimal_operator_simple hμ _ hM hl
    rcases Set.mem_insert_iff.mp hu with rfl|he
    · exact ordinary_simple r hr
    · obtain rfl := Set.mem_singleton_iff.mp he
      exact alternating_simple r hr
  have lower (d : ℕ) (hd : SmoothDegree d D₀) : r-2 ≤ d := by
    obtain ⟨m,hle,hp⟩ := descend_projective h (hm _) hs hd
    exact (projective_lower hr hu hμ hM hl hb hp).trans hle
  obtain ⟨m,hle,hp⟩ := hp.projective
  have he := le_antisymm hle (lower m hp.smooth)
  subst m
  exact ⟨hp,hp.smooth,fun d => lower d⟩

end
end BinomialPowerSums.AffineComparison
