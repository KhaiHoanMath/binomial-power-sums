import BinomialPowerSums.JetAffineLabels

/-! # The two parts of the prescribed tuple -/

namespace BinomialPowerSums.JetProduct

open CompanionJets
open FifthComplex (K L)
noncomputable section

abbrev Low (f : Label) := Σ j : TaylorIndex f, Fin (jetLength (taylorSlot f j))

abbrev High (f : Label) := highRows f × Fin f.order

def low (f : Label) (p : Low f) : L := derivatives (taylorSlot f p.1) p.2.val

def high (f : Label) (p : High f) : L := jet (f.companion p.1.val) p.2.val

def lows (t : Set Label) (p : Σ i : t, Low i.val) : L := low p.1.val p.2

def highs (t : Set Label) (p : Σ i : t, High i.val) : L := high p.1.val p.2

end
end BinomialPowerSums.JetProduct
