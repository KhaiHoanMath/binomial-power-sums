import BinomialPowerSums.DivisorialResidueShift
import BinomialPowerSums.DivisorialSerre
import BinomialPowerSums.DivisorialStratumBoundary

/-! # The logarithmic Gauss–Manin module of an SNC complement

For a smooth proper compactification with an adapted cover carrying
the global component labels, every Serre class containing the smooth
proper Gauss–Manin modules contains its logarithmic hypercohomology.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι] [Finite ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D))
  (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p U V))
  (hs : ∀ T : Finset ι, Smooth ((stratumIdeal D T).subschemeι ≫ p) ∧
      IsProper ((stratumIdeal D T).subschemeι ≫ p))
  (q : ℤ)

/-- Horizontality of the simultaneous residue to the smooth proper
intersections, in every cohomological degree. -/
theorem simultaneous_residue_horizontal (w : ℕ) (r : ℤ) (hr : ((w+1:ℕ):ℤ) + r = q) :
    (weightConnection p U h q (w+1)).Horizontal (strataConnection p D hs (w+1) r)
      (gradeMap p U q w ≫ (residueGroupIso p U D hc w q r hr).hom).hom := by
  intro x
  funext T
  have : Smooth ((stratumIdeal D T.1).subschemeι ≫ p) := (hs T.1).1
  let e := residueGroupIso p U D hc w q r hr
  change e.hom (gradeMap p U q w ((weightConnection p U h q (w+1)).deriv x)) T =
    (gaussManinConnection ((stratumIdeal D T.1).subschemeι ≫ p) r).deriv
      (e.hom (gradeMap p U q w x) T)
  unfold e
  rw [residueGroupIso_apply, residueGroupIso_apply]
  exact stratum_deriv p U D hc h (absolute_adapted_cover p U h) w T q r hr x

include hc hs in
theorem log_property [CompactSpace X] [Smooth p] [IsProper p]
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P) (hprop : ContainsSmoothProper P) :
    P (logConnection p U h q) :=
  log_property_of_residue p U D h hs q
    (fun w => residueGroupIso p U D hc w q (q-(w+1:ℕ)) (by omega))
    (fun w => simultaneous_residue_horizontal p U D hc h hs q w (q-(w+1:ℕ)) (by omega))
    hP hprop

end
end BinomialPowerSums.DivisorialLog
