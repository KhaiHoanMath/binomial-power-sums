import BoundaryStrata.EtaleChartSheafComparison
import BoundaryStrata.PeriodOpen
import BinomialPowerSums.AffineOpenFormSections
import BinomialPowerSums.DivisorialLogBasisComparison
import BinomialPowerSums.DivisorialOpenTarget

/-! # The logarithmic de Rham comparison on the resolution
This development assembles the comparison on the proper ambient. The first
map takes values in the restrictions of ambient forms to the complement.
The second uses the structure morphism of the open subscheme itself. -/
namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory DivisorialLog Opposite
noncomputable section
variable {k : Type} [Field k] [CharZero k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

/-- Comparison for the global sheaf complex on the selected resolution, with
the canonical map induced by inclusion of logarithmic forms. -/
theorem logarithmicComparison : QuasiIso (fullToPunctured R.toBase R.boundary.support.compl) :=
  fullToPunctured_quasiIso_of_basis R.toBase R.boundary.support.compl R.basisOpen R.isBasis_basisOpen
    (fun i n => UniversalExterior.isIso_exteriorUnit_affineOpen R.toBase _ (R.isAffine_puncturedBasisOpen i) n)
    R.basisLogComparison

/-- The target uses the intrinsic de Rham complex of the complement and its
ordinary direct image on the resolution. -/
theorem logarithmicComparison_openDeRham :
    QuasiIso (toOpenDeRham R.toBase R.boundary.support.compl) :=
  (toOpenDeRham_quasiIso_iff R.toBase R.boundary.support.compl).mpr R.logarithmicComparison

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen


namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory RelativeTopDeRham DivisorialLog
noncomputable section
variable {k : Type} [Field k] [CharZero k] {t c : ℕ}

/-- The complement isomorphism identifies the inclusion of the open subscheme
with the selected immersion of the original face ring into the resolution. -/
@[reassoc]
theorem faceModel_openIso_stratumMap (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
    (hB : restrictPolynomial v B ≠ 0) :
    (faceModel B v hB).openIso.hom ≫ stratumMap B v hB =
      Scheme.Opens.ι (X := (faceModel B v hB).sequence.last) (faceModel B v hB).boundary.support.compl := by
  have := (faceModel B v hB).unchanged
  change (complementIso _ _).hom ≫ (complementIso _ _).inv ≫ _ = _
  apply Iso.hom_inv_id_assoc

/-- In particular the comparison holds on each of the actual resolved
polynomial strata entering either binomial power sum period. -/
theorem faceModel_logarithmicComparison (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
    (hB : restrictPolynomial v B ≠ 0) :
    QuasiIso (fullToPunctured (faceModel B v hB).toBase (faceModel B v hB).boundary.support.compl) :=
  (faceModel B v hB).logarithmicComparison

end
end BinomialPowerSums.BoundaryResolution
