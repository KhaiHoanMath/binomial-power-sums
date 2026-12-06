import BinomialPowerSums.KatzOdaSheafInsertion
import BinomialPowerSums.SmoothScalarCharts
import BinomialPowerSums.BasisExactSheafification
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Exactness of the Katz–Oda sequence on a smooth ℚ(z)-scheme

The canonical presheaf maps are defined on every open. On the basis of
standard-smooth affine opens they fit into the transitivity exact sequence
in every positive exterior degree. Sheafification then gives short
exactness on the whole scheme. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ParameterCotangent
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K))
private abbrev V := SchemeForms.regularAlgebras p

private def parameterPresheafSequence (q : ℕ) :=
  ShortComplex.mk (dzP (V p) q) (Functor.whiskerLeft (V p) (baseProjectionNat (k := ℚ) («K» := K) (q+1)))
    (presheaf_proj_zero (V p) q)

private instance (priority := 50) scalarAlgebra (A : CommAlgCat.{0} K) : Algebra ℚ A :=
  ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra

private instance (priority := 50) scalarTower (A : CommAlgCat.{0} K) : IsScalarTower ℚ K A :=
  IsScalarTower.of_algebraMap_eq (R := ℚ) (S := K) (A := A) fun _ => rfl

private theorem exact_on_standard (q : ℕ) (U : Opens X)
    [Algebra.IsStandardSmooth K ((V p).obj (op U))] :
    ((parameterPresheafSequence p q).map
      ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op U))).ShortExact := by
  obtain ⟨hi,he,hs⟩ := canonical_short_exact_of_standardSmooth (A := (V p).obj (op U)) q
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (he x).1 hx
  · exact (ModuleCat.mono_iff_injective _).2 hi
  · exact (ModuleCat.epi_iff_surjective _).2 hs

/-- The degree-(q+1) Katz–Oda sequence, with left arrow insert-dz and
right arrow absolute-to-relative projection. -/
def parameterFormSequence (q : ℕ) :=
  (parameterPresheafSequence p q).map (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ))

/-- The canonical sequence of exterior form sheaves on any smooth
scheme over the rational function field. -/
theorem parameterFormSequence_shortExact [Smooth p] (q : ℕ) : (parameterFormSequence p q).ShortExact := by
  let G : Set (Opens X) := {U | IsAffineOpen U ∧ Algebra.IsStandardSmooth K ((V p).obj (op U))}
  let U : G → Opens X := Subtype.val
  have hU : Opens.IsBasis (Set.range U) := by
    simpa only [U, Subtype.range_coe] using SchemeForms.isBasis_standardSmooth p
  refine BasisSheafification.shortExact_of_basis U hU (parameterPresheafSequence p q) ?_
  intro i
  letI := i.2.2
  exact exact_on_standard p q i.1

end
end BinomialPowerSums.UniversalExterior
