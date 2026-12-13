import BinomialPowerSums.DerivedCyclicPeriods
import BinomialPowerSums.DivisorialWeightConnections
import BinomialPowerSums.SmoothProperConnections
import BinomialPowerSums.ClosedStratumCohomology

/-! # From horizontal residues to a Serre property of the open

The hypotheses in each positive weight refer to the individual
scheme-theoretic intersections. Since there are finitely many, the
comparison with their product gives a connection on the graded
hypercohomology. The exact sequences of the filtration then give
the assertion on the whole logarithmic complex.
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

variable {X : Scheme.{0}} {ι : Type} (p : X ⟶ Spec (.of K))
  (U : X.Opens) (D : ι → X.IdealSheafData)
  (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p U V))
  (hs : ∀ T : Finset ι, Smooth ((stratumIdeal D T).subschemeι ≫ p) ∧
      IsProper ((stratumIdeal D T).subschemeι ≫ p))
  (q : ℤ)

/-- The ordinary smooth proper Gauss–Manin connections on the intersections. -/
def strataConnection (w : ℕ) (r : ℤ) : Connection K (strataGroups p D w r) :=
  Connection.family (fun T : Labels ι w =>
    let _ := (hs T.1).1
    gaussManinConnection ((stratumIdeal D T.1).subschemeι ≫ p) r)

variable {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P) (hprop : ContainsSmoothProper P)

include hP hprop in
theorem strataConnection_mem [Finite ι] (w : ℕ) (r : ℤ) : P (strataConnection p D hs w r) := by
  let _ := Fintype.ofFinite ι
  unfold strataConnection
  apply hP.family
  intro T
  let _ := (hs T.1).1
  let _ := (hs T.1).2
  exact hprop _ ((stratumIdeal D T.1).subschemeι ≫ p) r

private theorem transported_projection {A B C : ModuleCat.{0} K} (g : A ⟶ B) (e : B ≅ C)
    (D : Connection K A) (E : Connection K C) (hg : D.Horizontal E (g ≫ e.hom).hom) :
    D.Horizontal (E.transport e.symm.toLinearEquiv) g.hom := by
  intro x
  have he := E.transport_horizontal e.symm.toLinearEquiv (e.hom (g x))
  change e.inv (E.deriv (e.hom (g x))) =
    (E.transport e.symm.toLinearEquiv).deriv (e.inv (e.hom (g x))) at he
  have hid (z : B) : e.inv (e.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  rw [hid] at he
  exact (hid (g (D.deriv x))).symm.trans ((congrArg (fun a => e.inv a) (hg x)).trans he)


/-- The implication uses only the two adjacent maps of each weight
exact sequence. It does not require the degeneration of a spectral sequence. -/
theorem log_property_of_residue [Finite ι] [CompactSpace X] [Smooth p] [IsProper p]
    (e : ∀ w : ℕ, hypercohomology (gradedSheafComplex p U w) q ≅
      strataGroups p D (w+1) (q-(w+1:ℕ)))
    (he : ∀ w, (weightConnection p U h q (w+1)).Horizontal
      (strataConnection p D hs (w+1) (q-(w+1:ℕ)))
      (gradeMap p U q w ≫ (e w).hom).hom)
    (hP : SerreClosed P) (hprop : ContainsSmoothProper P) :
    P (logConnection p U h q) := by
  let E (w : ℕ) := strataConnection p D hs (w+1) (q-(w+1:ℕ))
  let G (w : ℕ) := (E w).transport (e w).symm.toLinearEquiv
  let W := horizontalWeightsOfGrades p U h q G
    (fun w => transported_projection (gradeMap p U q w) (e w) _ _ (he w))
  refine W.log_property h hP (gaussManinConnection p q) (regularHyperIso_horizontal p U h q)
    (hprop X p q) ?_
  intro w
  exact hP.equiv (E w) (G w) (e w).symm.toLinearEquiv
    ((E w).transport_horizontal _) (strataConnection_mem p D hs hP hprop _ _)

end
end BinomialPowerSums.DivisorialLog
