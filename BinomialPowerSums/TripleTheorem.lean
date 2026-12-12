import BinomialPowerSums.TripleIndependence
import BinomialPowerSums.TripleBasisSubsets

/-! # Theorem 12.1 for the two cubic labels and the ordinary quartic

For each subset of the three labels the actual increments agree with
the prescribed lengths in every injective ordering. In the full triple
the five lengths are 2, 2, 2, 3, 2. The specified initial derivatives
generate the differential field as a field.
-/
namespace BinomialPowerSums.QuarticJet.Triple
open CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem relative_lengths {s : Set Label} (hs : s ⊆ triple)
    (ord : CompanionIndex s → ℕ) (hinj : Function.Injective ord) (i : CompanionIndex s) :
    relativeDepth ord i = jetLength i :=
  lengths_of_subset independent hs ord hinj i

theorem prescribed_basis {s : Set Label} (hs : s ⊆ triple) :
    IsTranscendenceBasis K (jetTuple s) :=
  basis_of_subset independent hs

theorem trdeg_formula {s : Set Label} (hs : s ⊆ triple) [Fintype s] :
    Algebra.trdeg K (jetField s) = ↑(∑ i : CompanionIndex s, jetLength i) :=
  trdeg_of_subset independent hs

theorem eleven_jet_basis :
    IsTranscendenceBasis K (jetTuple triple) ∧
    IntermediateField.adjoin K (Set.range (jetTuple triple)) = ⊤ ∧
    Algebra.trdeg K (jetField triple) = 11 :=
  ⟨(of_independent independent).1,generates_of_subset (Set.Subset.refl _),
    (of_independent independent).2⟩

end
end BinomialPowerSums.QuarticJet.Triple
