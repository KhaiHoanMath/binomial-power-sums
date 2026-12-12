import BinomialPowerSums.ClosedStratumHorizontal
import BinomialPowerSums.HypercohomologyDelayedSequence
import BinomialPowerSums.HypercohomologyShiftBoundary

/-! # The boundary after a signed delay

On hypercohomology the delayed insertion contributes exactly the
sign of the shift of the connecting arrow. The boundary therefore
corresponds to that of the initial sequence in translated degree.
-/

namespace BinomialPowerSums.BoundaryCone
noncomputable section
open CategoryTheory UniversalExterior HypercohomologyExact
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {G B : CochainComplex C ℕ} (f : degreeDelay G ⟶ B) (g : B ⟶ G)
  (hfg : f ≫ g = 0) (w : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The connecting endomorphism of a signed delayed sequence is
the connecting endomorphism of the original sequence in degree r. -/
theorem boundary_delay (hS : (ShortComplex.mk f g hfg).ShortExact)
    (F : C ⥤ D) [F.Additive] (q r : ℤ) (h : (w:ℤ) + r = q) :
    boundary F q (delayedSequence_shortExact f g hfg w hS) (shiftDelayIso (iteratedDelay G w)) ≫
        (delayGroupIso F G w q r h).hom =
      (delayGroupIso F G w q r h).hom ≫ boundary F r hS (shiftDelayIso G) :=
  boundary_shift (delayedSequence_shortExact f g hfg w hS) hS
    (shiftDelayIso (iteratedDelay G w)) (shiftDelayIso G) (w:ℤ) (delayedSequenceMap f g hfg w)
    (delayedSequenceMap_kernel f g hfg w) F q r h

end
end BinomialPowerSums.BoundaryCone

/-! # The connection on a delayed closed stratum

The signed delay used in the residue sequence translates the
cohomological degree of a stratum while preserving its Gauss–Manin
connection.
-/

namespace BinomialPowerSums.ClosedForms
open CategoryTheory AlgebraicGeometry DivisorialLog UniversalExterior
open ParameterCotangent RelativePeriodAlgebra PeriodSubquotient
open DerivedOpenDirectImage HypercohomologyExact VectorSheafScalars
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (I : X.IdealSheafData)

/-- The boundary on the degree-w delay of the direct image coincides with
Gauss–Manin on the closed scheme in degree q−w. -/
theorem delayed_deriv [Smooth (I.subschemeι ≫ p)] (w : ℕ) (q r : ℤ) (hr : (w:ℤ) + r = q)
    (x : hypercohomology (iteratedDelay (lowerComplex p I) w) q) :
    let d := boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q
      (delayedSequence_shortExact (insert p I) (project p I) (insert_project p I) w
        (sequence_shortExact p I)) (shiftDelayIso (iteratedDelay (lowerComplex p I) w))
    let e := delayGroupIso (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) (lowerComplex p I) w q r hr
    let s := restrictHyperIso ℚ K (TopCat.of X) r (ClosedForms.directComplex p I)
    let i := ClosedForms.directHypercohomologyIso p I r
    i.hom (s.inv (e.hom (d x))) =
      (gaussManinConnection (I.subschemeι ≫ p) r).deriv (i.hom (s.inv (e.hom x))) := by
  intro d e s i
  have h := BoundaryCone.boundary_delay
    (C := DerivedOpenDirectImage.Sh ℚ (TopCat.of X)) (D := ModuleCat.{0} ℚ)
    (insert p I) (project p I) (insert_project p I) w
    (sequence_shortExact p I) (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q r hr
  have hd : e.hom (d x) = boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) r
      (sequence_shortExact p I) (shiftDelayIso (lowerComplex p I)) (e.hom x) :=
    ConcreteCategory.congr_hom h x
  rw [hd]
  exact direct_deriv p I r (e.hom x)

end
end BinomialPowerSums.ClosedForms
