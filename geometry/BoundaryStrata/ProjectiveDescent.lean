import BoundaryStrata.SeedProjectiveFiltration
import BinomialPowerSums.ComparisonDescent
import BinomialPowerSums.ComparisonProjectiveReduction

/-!
# Descent of the least degree of a simple Gauss–Manin constituent

A simple connection realized in smooth cohomology in degree d has a
smooth projective realization in some degree at most d. The cover and
the compactification can each lower the degree. At the least possible
degree neither step can lower it.

For Proposition 11.3 this reduces the arithmetic comparison to closed
subschemes of finite projective spaces. No local monodromy bound is used
for the nonproper varieties or for singular compactifications.
-/

namespace BinomialPowerSums.AffineComparison

open AlgebraicGeometry CategoryTheory DivisorialLog ParameterCotangent
open PeriodSubquotient RelativePeriodAlgebra ProjectiveEmbedding BoundaryResolution
open DifferentialBound DifferentialEquation HarmonicPeriods
open GeometricObstruction.Ramified.Arithmetic
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard standard_smooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- Projectivization for arbitrary cohomological degree, with no
equidimensionality assumption relating the scheme to that degree. -/
theorem projectivizes_charts : ProjectivizesCharts := by
  intro A _ _ _ _ W _ _ D q hD hf
  let C := closureResolution (k:=K) A
  have : IsProjective C.resolved.toBase := C.resolved_projective
  rcases C.resolved.simple_affine_constituent A C.over_base q hD hf with
    ha | ⟨w,hw,T,hT⟩
  · exact ⟨q,le_rfl,TorusProjectiveDegree.projectiveDegree_of_realization D q
      C.resolved.toBase C.resolved.smooth ha⟩
  · let i := (stratumIdeal C.resolved.components T.1).subschemeι
    have : IsClosedImmersion i := inferInstance
    have : IsProjective (i ≫ C.resolved.toBase) :=
      projective_closed_comp i C.resolved.toBase
    refine ⟨q-(w+1),by omega,TorusProjectiveDegree.projectiveDegree_of_realization D _
      (i ≫ C.resolved.toBase) (C.resolved.smooth_proper_stratum T.1).1 ?_⟩
    have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
    rw [hd]
    exact hT

variable {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V} {d : ℕ}

theorem projective_descent (hG : G.Simple) (hd : SmoothDegree d G) :
    ∃ m ≤ d, ProjectiveDegree m G :=
  descend_projective projectivizes_charts (horizontal_below _) hG hd

theorem least_smooth_iff_projective (hG : G.Simple) :
    IsLeast {m | SmoothDegree m G} d ↔ IsLeast {m | ProjectiveDegree m G} d := by
  constructor
  · intro h
    obtain ⟨m,hm,hp⟩ := projective_descent hG h.1
    have he := le_antisymm hm (h.2 hp.smooth)
    subst m
    exact ⟨hp,fun _ hx => h.2 (ProjectiveDegree.smooth hx)⟩
  · intro h
    refine ⟨ProjectiveDegree.smooth h.1,fun n hn => ?_⟩
    obtain ⟨m,hm,hp⟩ := projective_descent hG hn
    exact (h.2 hp).trans hm

/-- The remaining arithmetic input for the least degree concerns
only projective cohomology in degrees 1 through r−3. -/
theorem seed_sharp_of_projective_curvature {r μ : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hb : ProjectiveCurvatureBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) :=
  sharp_of_projective hr hu hμ hM hl projectivizes_charts horizontal_below
    (TorusProjectiveDegree.seed_minimal_operator_projective hr hu hμ hM hl) hb

/-- A version involving reduction only on integral cochains. -/
theorem seed_sharp_of_projective_cochains {r μ : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hb : ProjectiveCochainsBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) :=
  seed_sharp_of_projective_curvature hr hu hμ hM hl hb.curvature

end
end BinomialPowerSums.AffineComparison
