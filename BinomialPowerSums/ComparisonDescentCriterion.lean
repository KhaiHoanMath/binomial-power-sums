import BinomialPowerSums.ComparisonDescentSegments

/-!
# A local pole criterion for sharpness in Proposition 11.3

The arithmetic upper bound need only be proved for integral standard smooth
algebras. The second hypothesis concerns the horizontal exact segment
on adjoining one chart. Without any gluing hypothesis we still obtain a
dichotomy between full growth on a chart and occurrence in the classes
vanishing on the cover.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open DifferentialBound DifferentialEquation HarmonicPeriods SeedSharp SeedPropagation
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] standard_smooth

def StandardBoundBelow (q : ℕ) :=
  ∀ k : ℕ, k+1 < q → ∀ (A : Type) [CommRing A] [Algebra K A]
    [Algebra.IsStandardSmooth K A] [IsDomain A], PoleBound A k

def StandardGrowth (k q : ℕ) :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.IsStandardSmooth K A) (_ : IsDomain A),
    PoleGrowth A k q

variable {r μ k : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 2 ≤ r)
  (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

local notation "G" => scalarOperatorConnection (differentialCoefficients M)

private theorem simple_seed : (G).Simple := by
  apply minimal_operator_simple hμ _ hM hl
  rcases Set.mem_insert_iff.mp hu with rfl|h
  · exact ordinary_simple r hr
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact alternating_simple r hr

theorem chart_growth (h : ChartOccurrence G (k+1 : ℕ)) : StandardGrowth k (r-2) := by
  obtain ⟨A,_,_,_,_,h⟩ := h
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,standard_pole_growth hr hu hμ hM hl h⟩

/-- A constituent which is visible on even one finite family of restrictions
forces full denominator growth on some standard smooth algebra. -/
theorem growth_or_invisible {X : Scheme.{0}} {p : X ⟶ Spec (.of K)} [Smooth p]
    {I : Type} [Finite I] (C : I → Chart p)
    (h : (G).IsSubquotientOf (gaussManinConnection p (k+1 : ℕ))) :
    StandardGrowth k (r-2) ∨ (G).IsSubquotientOf (invisible C (k+1 : ℕ)) :=
  (chart_or_kernel C (simple_seed hr hu hμ hM hl) h).imp_left
    (chart_growth hr hu hμ hM hl)

theorem lower_of_horizontal {d : ℕ} (hm : HorizontalBelow (r-2))
    (hb : StandardBoundBelow (r-2)) (h : SmoothDegree d G) : r-2 ≤ d := by
  by_contra! hd
  obtain ⟨k,hk,hc⟩ := chart_of_horizontal hm hd (simple_seed hr hu hμ hM hl) h
  cases k with
  | zero =>
    obtain ⟨A,_,_,_,_,hg⟩ := hc
    exact higher_seeds_exclude_degree_zero (structureMap A) (r:=r) (by omega) hu hμ hM hl hg
  | succ k =>
    obtain ⟨A,_,_,_,_,hg⟩ := chart_growth hr hu hμ hM hl hc
    exact (not_le.mpr hd) ((hg.le (hb k (by omega) A)).trans hk)

theorem sharp_of_horizontal (hp : ProjectiveDegreeAtMost (r-2) G)
    (hm : HorizontalBelow (r-2)) (hb : StandardBoundBelow (r-2)) :
    ProjectiveDegree (r-2) G ∧ IsLeast {j | SmoothDegree j G} (r-2) := by
  have lower (d : ℕ) (hd : SmoothDegree d G) := lower_of_horizontal hr hu hμ hM hl hm hb hd
  obtain ⟨m,hm,hreal⟩ := hp.projective
  have heq := le_antisymm hm (lower m hreal.smooth)
  subst m
  exact ⟨hreal,hreal.smooth,fun d hd => lower d hd⟩

end
end BinomialPowerSums.AffineComparison
