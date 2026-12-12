import BinomialPowerSums.KatzOdaBoundary
import BinomialPowerSums.KatzOdaScalar
import BinomialPowerSums.DerivedBoundaryExtension
import BinomialPowerSums.HypercohomologyLeibniz

/-! # The Leibniz rule on Katz–Oda hypercohomology

We apply the connecting-map commutator to multiplication by a rational
function on the absolute complex. Its defect has already been computed
before sheafification. The result involves the actual endomorphisms
induced on hypercohomology by multiplication by the function and by
its derivative.
-/

namespace BinomialPowerSums.ParameterCotangent
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
open HypercohomologyExact RelativePeriodAlgebra DerivedBoundary HomologicalComplex
noncomputable section
attribute [local instance] HasDerivedCategory.standard
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {T : TopCat.{0}} (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K)
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev R := relativeOverBase (k:=ℚ) V

/-- The scalar lift in the actual Katz–Oda sequence, extended by zero
in negative degrees. -/
def katzOdaScalarLift (a : K) :
    GradedLift ((katzOdaSequence V).map (emb.extendFunctor _))
      (extendMap (delayMap (scalarRelative V a)) emb)
      (extendMap (scalarRelative V a) emb)
      (extendMap (scalarRelative V (rationalParameter.deriv a)) emb ≫ (shiftDelayIso (R V)).inv) := by
  refine extendLift (dzInclusion V) (baseProjectionSheafComplex (k:=ℚ) V)
    (katzOdaSequence V).zero (scalarRelative V a)
    (scalarRelative V (rationalParameter.deriv a)) (scalarAbsolute V a)
    ?_ (scalarAbsolute_proj V a) (scalarAbsolute_d V a)
  intro n
  cases n with
  | zero => exact (Limits.isZero_zero _).eq_of_src _ _
  | succ n => exact scalarAbsolute_dz V a n

/-- The linear action of a rational function by its action on relative forms. -/
abbrev scalarOnCohomology (a : K) (q : ℤ) :
    DivisorialLog.hypercohomology (R V) q ⟶ DivisorialLog.hypercohomology (R V) q :=
  (derivedGroup (DerivedOpenDirectImage.sections ℚ T) q).map (scalarRelative V a)

/-- The connecting homomorphism is a derivation for the actual scalar
action on relative hypercohomology. -/
theorem katzOdaBoundaryOfExact_leibniz
    (h : (katzOdaSequence V).ShortExact) (a : K) (q : ℤ) :
    scalarOnCohomology V a q ≫ katzOdaBoundaryOfExact h q =
      katzOdaBoundaryOfExact h q ≫ scalarOnCohomology V a q +
        scalarOnCohomology V (rationalParameter.deriv a) q :=
  boundary_leibniz h (shiftDelayIso (R V)) (katzOdaScalarLift V a)
    (delayMap_natural (scalarRelative V a)) (DerivedOpenDirectImage.sections ℚ T) q

/-- The formula for the structure map of any smooth scheme over ℚ(z). -/
theorem katzOdaBoundary_leibniz {X : Scheme} (p : X ⟶ Spec (.of K)) [Smooth p]
    (a : K) (q : ℤ) :
    scalarOnCohomology (SchemeForms.regularAlgebras p) a q ≫ katzOdaBoundary p q =
      katzOdaBoundary p q ≫ scalarOnCohomology (SchemeForms.regularAlgebras p) a q +
        scalarOnCohomology (SchemeForms.regularAlgebras p) (rationalParameter.deriv a) q :=
  katzOdaBoundaryOfExact_leibniz _ (katzOdaSequence_shortExact p) a q

end
end BinomialPowerSums.ParameterCotangent
