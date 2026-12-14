import BinomialPowerSums.FifthRelativeGalois
import BinomialPowerSums.FifthRelativeBasisCriterion
import BinomialPowerSums.TripleTheorem

/-!
# Fifth-power derivative bases over the complete lower companion field

The coefficient field contains every derivative of the two ordinary
cubic companions, the alternating cubic seed, and the two ordinary
quartic companions. Its proved transcendence degree is eleven. The
actual relative conifold argument contributes precisely four more
degrees, with every shifted quartet as a relative transcendence basis.
-/

namespace BinomialPowerSums.FifthComplex.RelativeToLower

open CompanionJets
open scoped LaurentSeries PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000

local instance relativeLowerLaurentAlgebra : Algebra K L := RatFunc.liftAlgebra ℂ L

/-- The complete derivative field of the five already proved lower companions. -/
abbrev lowerField : IntermediateField K L := jetField QuarticJet.triple

/-- The complete lower field with every derivative of the fifth-power seed adjoined. -/
abbrev jointField : IntermediateField lowerField L := RelativeBasis.field lowerField

/-- Every shifted quartet of fifth-power derivatives, in the actual joint field. -/
abbrev quartet (k : ℕ) : Fin 4 → jointField := RelativeBasis.quartet lowerField k

/-- The fifth seed contributes exactly four transcendental degrees over
the full lower derivative field. -/
theorem relative_trdeg : Algebra.trdeg lowerField jointField = 4 :=
  RelativeBasis.trdeg lowerField FifthRelativeGalois.four_seed_jets_over_lower

/-- Four consecutive fifth-power derivatives generate the full relative field. -/
theorem quartet_generates (k : ℕ) :
    IntermediateField.adjoin lowerField (Set.range (quartet k)) = ⊤ :=
  RelativeBasis.quartet_generates lowerField k

/-- Every shifted quartet is a relative transcendence basis. -/
theorem quartet_basis (k : ℕ) : IsTranscendenceBasis lowerField (quartet k) :=
  RelativeBasis.shifted_basis lowerField FifthRelativeGalois.four_seed_jets_over_lower k

theorem shifted_independent (k : ℕ) :
    AlgebraicIndependent lowerField (fun i : Fin 4 => complexJet (k+i.val)) :=
  RelativeBasis.shifted_independent lowerField
    FifthRelativeGalois.four_seed_jets_over_lower k

/-- The lower eleven jets and any shifted fifth quartet form a joint basis. -/
theorem fifteen_jet_basis (k : ℕ) :
    IsTranscendenceBasis K
      (Sum.elim (quartet k)
        (algebraMap lowerField jointField ∘ jetTuple QuarticJet.triple)) :=
  RelativeBasis.joint_basis lowerField FifthRelativeGalois.four_seed_jets_over_lower
    (jetTuple QuarticJet.triple) QuarticJet.Triple.eleven_jet_basis.1 k

/-- The complete joint derivative field has exact transcendence degree fifteen. -/
theorem joint_trdeg : Algebra.trdeg K jointField = 15 := by
  have h := RelativeBasis.total_trdeg lowerField
    FifthRelativeGalois.four_seed_jets_over_lower 11
    QuarticJet.Triple.eleven_jet_basis.2.2
  norm_num at h ⊢
  exact h

end
end BinomialPowerSums.FifthComplex.RelativeToLower
