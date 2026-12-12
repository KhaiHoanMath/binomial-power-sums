import BinomialPowerSums.DivisorialWeightConnections
import BinomialPowerSums.DivisorialGradedParameter

/-! # Weight and graded connecting maps

The connection on a filtered piece and the connecting endomorphism
of its intrinsic Katz–Oda sequence agree under restriction of scalars.
The induced maps to the graded pieces then intertwine the two
connecting maps by naturality.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior SchemeForms
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars DerivedBoundary
open RingComplex
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))
    (h₀ : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V))
    (q : ℤ) (w : ℕ)

private abbrev W := weightComplex p U w
private abbrev GR := gradedSheafComplex p U w
private abbrev R := regularAlgebras p

/-- Connecting endomorphism of the intrinsic filtered sequence. -/
def weightBoundary :
    let M := hypercohomology ((restrictQ (TopCat.of X)).obj (W p U w)) q
    M ⟶ M :=
  HypercohomologyExact.boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q
    (weightSequence_shortExact p U h h₀ w)
    (shiftDelayIso ((restrictQ (TopCat.of X)).obj (W p U w)))

/-- Connecting endomorphism of the intrinsic graded sequence. -/
def gradedBoundary :
    let M := hypercohomology ((restrictQ (TopCat.of X)).obj (GR p U w)) q
    M ⟶ M :=
  HypercohomologyExact.boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q
    (gradedSequence_shortExact p U h h₀ w)
    (shiftDelayIso ((restrictQ (TopCat.of X)).obj (GR p U w)))

private theorem weightBoundary_conjugate :
    let T := TopCat.of X
    let H := hyperFunctor ℚ T q
    let e := relativeWeightIso p U h w
    boundaryOfExact (R p) U (some w) (sequence_shortExact p U (some w) h) q ≫ H.map e.hom =
      H.map e.hom ≫ weightBoundary p U h h₀ q w :=
  HypercohomologyExact.boundary_naturality (sequence_shortExact p U (some w) h)
    (weightSequence_shortExact p U h h₀ w) (weightSequenceIso p U h h₀ w).hom
    (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q (shiftDelayIso (relative (R p) U (some w)))
    (shiftDelayIso ((restrictQ (TopCat.of X)).obj (W p U w)))
    (delayMap_natural (relativeWeightIso p U h w).hom)

private theorem weightBoundary_compare :
    let T := TopCat.of X
    let H := hyperFunctor ℚ T q
    let f := (weightIso p U h w).hom
    let g := (restrictQ T).map f
    restrictedBoundaryOfExact (R p) U (some w) (sequence_shortExact p U (some w) h) q ≫ H.map g =
      H.map g ≫ weightBoundary p U h h₀ q w := by
  let T := TopCat.of X
  let H := hyperFunctor ℚ T q
  let e := relativeIso (R p) U (some w)
  let g := (restrictQ T).map (weightIso p U h w).hom
  let b := boundaryOfExact (R p) U (some w) (sequence_shortExact p U (some w) h) q
  let b' := weightBoundary p U h h₀ q w
  have hn : b ≫ H.map (e.hom ≫ g) = H.map (e.hom ≫ g) ≫ b' :=
    weightBoundary_conjugate p U h h₀ q w
  change (H.map e.inv ≫ b ≫ H.map e.hom) ≫ H.map g = H.map g ≫ b'
  rw [Category.assoc, Category.assoc, ← H.map_comp, hn, ← Category.assoc, ← H.map_comp,
    Iso.inv_hom_id_assoc]

private theorem restrict_natural {T : TopCat.{0}} {A B : CochainComplex (AffineDirectImage.Sh K T) ℕ}
    (f : A ⟶ B) (x : hypercohomology A q) :
    (restrictHyperIso ℚ K T q B).hom (hyperMap f q x) =
      (hyperFunctor ℚ T q).map ((restrictQ T).map f) ((restrictHyperIso ℚ K T q A).hom x) := by
  have he : res.map (hyperMap f q) ≫ (restrictHyperIso ℚ K T q B).hom =
      (restrictHyperIso ℚ K T q A).hom ≫ (hyperFunctor ℚ T q).map ((restrictQ T).map f) :=
    (hypercohomologyRestriction ℚ K T q).hom.naturality f
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) x

/-- On a weight piece the connection is given by the boundary after
restricting scalars to ℚ. -/
theorem weightConnection_restricted (x : hypercohomology (weightComplex p U w) q) :
    (restrictHyperIso ℚ K (TopCat.of X) q (weightComplex p U w)).hom
        ((weightConnection p U h q w).deriv x) =
      weightBoundary p U h h₀ q w
        ((restrictHyperIso ℚ K (TopCat.of X) q (weightComplex p U w)).hom x) := by
  let T := TopCat.of X
  let A := sheafComplex (R p) U (some w)
  let i := restrictHyperIso ℚ K T q A
  let e := weightIso p U h w
  let D := ringConnection p U h q (some w)
  obtain ⟨y, rfl⟩ := ((hyperFunctor K T q).mapIso e).toLinearEquiv.surjective x
  have hc : i.hom (D.deriv y) =
      restrictedBoundaryOfExact (R p) U (some w) (sequence_shortExact p U (some w) h) q (i.hom y) :=
    connectionOfExact_restricted (R p) U (some w) (sequence_shortExact p U (some w) h) q y
  have hh : (weightConnection p U h q w).deriv (hyperMap e.hom q y) =
      hyperMap e.hom q (D.deriv y) :=
    (weightIso_horizontal p U h q w y).symm
  change (restrictHyperIso ℚ K T q (W p U w)).hom
      ((weightConnection p U h q w).deriv (hyperMap e.hom q y)) =
    weightBoundary p U h h₀ q w ((restrictHyperIso ℚ K T q (W p U w)).hom (hyperMap e.hom q y))
  rw [hh]
  refine (restrict_natural q e.hom (D.deriv y)).trans ?_
  refine (congrArg (fun z => (hyperFunctor ℚ T q).map ((restrictQ T).map e.hom) z) hc).trans ?_
  refine (ConcreteCategory.congr_hom (weightBoundary_compare p U h h₀ q w) (i.hom y)).trans ?_
  exact congrArg (fun z => weightBoundary p U h h₀ q w z) (restrict_natural q e.hom y).symm

/-- Projection to a graded piece commutes with the connecting map.
No connection on that graded piece has to be chosen. -/
theorem gradeMap_restricted (x : hypercohomology (weightComplex p U (w+1)) q) :
    (restrictHyperIso ℚ K (TopCat.of X) q (gradedSheafComplex p U w)).hom
        (gradeMap p U q w ((weightConnection p U h q (w+1)).deriv x)) =
      gradedBoundary p U h h₀ q w
        ((restrictHyperIso ℚ K (TopCat.of X) q (gradedSheafComplex p U w)).hom
          (gradeMap p U q w x)) := by
  let T := TopCat.of X
  let H := hyperFunctor ℚ T q
  let f := (gradeSequence p U w).g
  let g := (restrictQ T).map f
  have hn : weightBoundary p U h h₀ q (w+1) ≫ H.map g =
      H.map g ≫ gradedBoundary p U h h₀ q w :=
    HypercohomologyExact.boundary_naturality
      (C := DerivedOpenDirectImage.Sh ℚ (TopCat.of X)) (D := ModuleCat.{0} ℚ)
      (weightSequence_shortExact p U h h₀ (w+1))
      (gradedSequence_shortExact p U h h₀ w) (toGraded p U h h₀ w)
      (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q
      (shiftDelayIso ((restrictQ T).obj (W p U (w+1))))
      (shiftDelayIso ((restrictQ T).obj (GR p U w))) (delayMap_natural g)
  refine (restrict_natural q f ((weightConnection p U h q (w+1)).deriv x)).trans ?_
  refine (congrArg (fun z => H.map g z) (weightConnection_restricted p U h h₀ q (w+1) x)).trans ?_
  refine (ConcreteCategory.congr_hom hn ((restrictHyperIso ℚ K T q (W p U (w+1))).hom x)).trans ?_
  exact congrArg (fun z => gradedBoundary p U h h₀ q w z) (restrict_natural q f x).symm

end
end BinomialPowerSums.DivisorialLog
