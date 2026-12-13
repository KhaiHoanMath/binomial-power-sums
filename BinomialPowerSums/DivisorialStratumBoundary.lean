import BinomialPowerSums.DivisorialGradedConnection
import BinomialPowerSums.DivisorialStratumResidue
import BinomialPowerSums.DivisorialGradedParameterSections
import BinomialPowerSums.ClosedStratumDelayed

/-! # The morphism of Katz–Oda sequences for each individual residue

Inserting dz in the shifted target has sign (-1)^(w+1). Consequently
the residue on the kernel is precisely the one-place delay of the
residue on the quotient. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ClosedForms RingComplex
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D))
  (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p U V))
  (h₀ : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V))
  (w : ℕ) (T : Labels ι (w+1))
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 750000

/-- Projection of the graded sequence to the signed delay of the ordinary
Katz–Oda sequence of one closed stratum. -/
def stratumSequenceHom :
    gradedSequence p U h h₀ w ⟶
      delayedSequence (ClosedForms.insert p (stratumIdeal D T.1))
        (ClosedForms.project p (stratumIdeal D T.1)) (insert_project p (stratumIdeal D T.1)) (w+1) :=
  stratumSequenceComparison p U D hc w T (gradedInsert p U h h₀ w) (gradedProject p U h h₀ w)
    (fun V hV => gradedInsert_unit p U h h₀ V hV w)
    (fun V hV => gradedProject_unit p U h h₀ V hV w)
    (gradedInsert_project p U h h₀ w)

theorem stratumSequenceHom_shift (n : ℕ) :
    (stratumSequenceHom p U D hc h h₀ w T).τ₁.f (n+1) =
      (stratumSequenceHom p U D hc h h₀ w T).τ₃.f n := rfl

theorem stratumSequenceHom_relative :
    (stratumSequenceHom p U D hc h h₀ w T).τ₃ = lowerStratumResidue p U D hc w T ℚ := rfl

end
end BinomialPowerSums.DivisorialLog

/-! # Horizontality at a single intersection

Projection to a graded piece, followed by its residue at one stratum,
intertwines the weight connection with the Gauss–Manin connection of
that stratum in translated degree. The shift and residue signs cancel
before the comparison to the de Rham cohomology of the stratum.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry UniversalExterior VectorSheafScalars
open HypercohomologyExact DerivedBoundary ParameterCotangent RelativePeriodAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 800000
variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D))
  (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p U V))
  (h₀ : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V))
  (w : ℕ) (T : Labels ι (w+1)) (q r : ℤ) (hr : ((w+1:ℕ):ℤ) + r = q)
  [Smooth ((stratumIdeal D T.1).subschemeι ≫ p)]

private abbrev I := stratumIdeal D T.1

/-- The connecting map commutes with residue in the delayed target. -/
theorem stratumBoundary_comm :
    let J := I D w T
    let d := boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q
      (delayedSequence_shortExact (ClosedForms.insert p J) (ClosedForms.project p J)
        (ClosedForms.insert_project p J) (w+1) (ClosedForms.sequence_shortExact p J))
      (shiftDelayIso (iteratedDelay (ClosedForms.lowerComplex p J) (w+1)))
    let f := hyperMap (lowerStratumResidue p U D hc w T ℚ) q
    gradedBoundary p U h h₀ q w ≫ f = f ≫ d :=
  HypercohomologyExact.boundary_naturality
    (C := DerivedOpenDirectImage.Sh ℚ (TopCat.of X)) (D := ModuleCat.{0} ℚ)
    (RingComplex.gradedSequence_shortExact p U h h₀ w)
    (delayedSequence_shortExact (ClosedForms.insert p (I D w T)) (ClosedForms.project p (I D w T))
      (ClosedForms.insert_project p (I D w T)) (w+1) (ClosedForms.sequence_shortExact p (I D w T)))
    (stratumSequenceHom p U D hc h h₀ w T) (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q
    (shiftDelayIso ((RingComplex.restrictQ (TopCat.of X)).obj (gradedSheafComplex p U w)))
    (shiftDelayIso (iteratedDelay (ClosedForms.lowerComplex p (I D w T)) (w+1)))
    (delayMap_natural (lowerStratumResidue p U D hc w T ℚ))

include h₀ in
/-- After restriction of scalars the projected residue takes the
weight connection to the ordinary Gauss–Manin connection. -/
theorem stratum_deriv (x : hypercohomology (weightComplex p U (w+1)) q) :
    let J := stratumIdeal D T.1
    let t := restrictHyperIso ℚ K (TopCat.of X) q (gradedSheafComplex p U w)
    let f := hyperMap (lowerStratumResidue p U D hc w T ℚ) q
    let e := delayGroupIso (DerivedOpenDirectImage.sections ℚ (TopCat.of X))
      (ClosedForms.lowerComplex p J) (w+1) q r hr
    let s := restrictHyperIso ℚ K (TopCat.of X) r (ClosedForms.directComplex p J)
    let i := ClosedForms.directHypercohomologyIso p J r
    i.hom (s.inv (e.hom (f (t.hom (gradeMap p U q w ((weightConnection p U h q (w+1)).deriv x)))))) =
      (gaussManinConnection (J.subschemeι ≫ p) r).deriv
        (i.hom (s.inv (e.hom (f (t.hom (gradeMap p U q w x)))))) := by
  intro J t f e s i
  let y := t.hom (gradeMap p U q w x)
  have hc' := ConcreteCategory.congr_hom (stratumBoundary_comm p U D hc h h₀ w T q) y
  have hh : t.hom (gradeMap p U q w ((weightConnection p U h q (w+1)).deriv x)) =
      gradedBoundary p U h h₀ q w y := gradeMap_restricted p U h h₀ q w x
  rw [hh]
  exact (congrArg (fun z => i.hom (s.inv (e.hom z))) hc').trans
    (ClosedForms.delayed_deriv p J (w+1) q r hr (f y))

end
end BinomialPowerSums.DivisorialLog
