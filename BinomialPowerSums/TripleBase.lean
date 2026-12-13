import BinomialPowerSums.QuarticJetConnection
import BinomialPowerSums.PrimeJetWronskian

/-! # The two cubic seed pairs and the Franel primitive -/

namespace BinomialPowerSums.QuarticJet.SeedTriple
open CompanionJets Companions PrimeJet
open scoped LaurentSeries
noncomputable section

abbrev F3 := series (ordinaryCompanion 3 0)
abbrev T3 := series (alternatingCompanion 3 0)
abbrev W3 : L := (liftQ PrimeJet.W : LaurentSeries ℂ)

def A0 : Set L := {F3,laurentD F3,T3,laurentD T3}
def A : Set L := insert W3 A0

end
end BinomialPowerSums.QuarticJet.SeedTriple
