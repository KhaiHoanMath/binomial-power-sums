import BinomialPowerSums.KatzOdaSheafExact
import BinomialPowerSums.RightDegreeDelay
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! # The canonical short exact sequence of de Rham complexes

In degree zero the projection is an isomorphism. In positive degrees
the kernel is insertion of dz and the differential on that kernel is
minus the relative de Rham differential. This gives the short exact
sequence of complexes used to define the Gauss–Manin connection. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped ZeroObject
noncomputable section
local notation "K" => RatFunc ℚ


variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K))
private abbrev V := SchemeForms.regularAlgebras p
private abbrev F := relativeOverBase (k := ℚ) (V p)
private abbrev A := fromAlgebraPresheaf (V p ⋙ lowerAlgebras ℚ K)

private def shiftedDz : (q : ℕ) → (degreeDelay (F p)).X q ⟶ (A p).X q
  | 0 => 0
  | q+1 => insertDzSheaf (V p) q

private def shiftedInsertion : degreeDelay (F p) ⟶ A p :=
  CochainComplex.ofHom (shiftedDz p) (fun q => by
    cases q with
    | zero =>
      change (0 : _ ⟶ _) ≫ (A p).d 0 1 = (degreeDelay (F p)).d 0 1 ≫ insertDzSheaf (V p) 0
      erw [degreeDelay_zero_d, zero_comp, zero_comp]
    | succ q =>
      change insertDzSheaf (V p) q ≫ (A p).d (q+1) (q+2) =
        (degreeDelay (F p)).d (q+1) (q+2) ≫ insertDzSheaf (V p) (q+1)
      rw [degreeDelay_succ_d]
      erw [Preadditive.neg_comp]
      exact insertDzSheaf_d (V p) q)

/-- The canonical Katz–Oda sequence of sheaf complexes over ℚ. -/
def katzOdaSequence :=
  ShortComplex.mk (shiftedInsertion p) (baseProjectionSheafComplex (k := ℚ) (V p)) (by
    apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | zero => exact zero_comp
    | succ q => exact insertDzSheaf_proj (V p) q)

/-- Short exactness for every smooth scheme over ℚ(z), in all degrees. -/
theorem katzOdaSequence_shortExact [Smooth p] : (katzOdaSequence p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  cases q with
  | zero =>
    let T := (katzOdaSequence p).map (HomologicalComplex.eval _ _ 0)
    have hu : IsIso T.g := baseProjectionSheafComplex_iso_zero (k := ℚ) (V p)
    refine ShortComplex.ShortExact.mk' ((T.exact_iff_mono (by rfl)).2 (inferInstance : Mono T.g)) ?_ ?_
    · have hz : IsZero T.X₁ := isZero_zero _
      exact hz.mono T.f
    · exact (inferInstance : Epi T.g)
  | succ q => exact parameterFormSequence_shortExact p q

end
end BinomialPowerSums.UniversalExterior
