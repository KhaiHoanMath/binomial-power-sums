import BinomialPowerSums.CurveFormClass
import BinomialPowerSums.DixonProjectiveModel
import BinomialPowerSums.DixonDifferentialOverlap

namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped AlgebraicGeometry
open SchemeForms FullAffine OpenHypercohomology
noncomputable section
variable {k : Type} [Field k] (t : k) (ht : t ≠ 0)
attribute [local instance] chart_open
set_option backward.isDefEq.respectTransparency false

/-- The image in the smooth projective cubic of either actual affine chart. -/
abbrev chartOpen (s : Bool) := chartMap t s ht ''ᵁ ⊤

/-- Coordinates on the image of the Weierstrass chart as an open of the projective model. -/
abbrev chartCoordinateMap (s : Bool) :=
  chartCoordinates (toBase t) (chartMap t s ht) (chart_over t s ht)

/-- The two algebraic representatives, with the sign arising from the
coordinate change exchanging Y and Z. -/
def chartForm (hΔ : t^3*(1-27*t) ≠ 0) (s : Bool) :
    (omegaPresheaf (toBase t)).obj (op (chartOpen t ht s)) :=
  if s then pullOne (chartCoordinateMap t ht s) (invariantForm t hΔ)
    else -(pullOne (chartCoordinateMap t ht s) (invariantForm t hΔ))

private lemma chartOpens_cover : ⊤ ≤ iSup (chartOpen t ht) := by
  have hc := (cover t ht).iSup_opensRange
  change ⨆ i : Bool, (chartMap t i ht).opensRange = ⊤ at hc
  have hfun : chartOpen t ht = fun i ↦ (chartMap t i ht).opensRange :=
    funext fun i ↦ (chartMap t i ht).image_top_eq_opensRange
  rw [hfun]
  exact le_of_eq hc.symm

/-- Once the coordinate transition has been evaluated on the intersection
of the two actual chart images, the invariant differential is a global
regular one-form on the projective cubic. -/
theorem existsUnique_globalInvariantForm (hΔ : t^3*(1-27*t) ≠ 0)
    (hover : ∀ i j : Bool,
      (omegaPresheaf (toBase t)).map (Opens.infLELeft (chartOpen t ht i) (chartOpen t ht j)).op (chartForm t ht hΔ i) =
      (omegaPresheaf (toBase t)).map (Opens.infLERight (chartOpen t ht i) (chartOpen t ht j)).op (chartForm t ht hΔ j)) :
    ∃! s : (omegaSheaf (toBase t)).obj.obj (op ⊤), ∀ i,
      (omegaSheaf (toBase t)).obj.map (homOfLE (show chartOpen t ht i ≤ ⊤ from le_top)).op s =
      regularize (toBase t) (chartOpen t ht i) (chartForm t ht hΔ i) :=
  existsUnique_globalForm (toBase t) _ (chartOpens_cover t ht) _ hover

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
