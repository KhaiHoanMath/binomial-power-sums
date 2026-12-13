import BinomialPowerSums.HalfWronskian
import BinomialPowerSums.HalfEarlier
import BinomialPowerSums.SharedPrimeOddExpansion

/-! # The cancelling combination for two alternating exponents -/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries PrimeJet CompanionJets Companions
open scoped PowerSeries
noncomputable section

def row (s j : ℕ) := mk (alternatingCompanion (s+1) j)
def amp (s j : ℕ) := (halfPrimeCoefficient s j : ℚ)/2
def cross (s t j : ℕ) :=
  C (amp t j) * (row s j * H t) - C (amp s j) * (row t j * H s)

variable {s j : ℕ}

theorem amp_pos (hjs : j < (s+1)/2) : 0 < amp s j := by
  have hp := halfPrimeCoefficient_pos s j (by omega)
  exact div_pos (by exact_mod_cast hp) (by decide)

theorem row_jump (hs : 3 ≤ s) (hj : 2 ≤ j) (hjs : j < (s+1)/2) :
    Jump edge (2*j-2) (row s j) := by
  rw [show 2*j-2=2*(j-1) by omega]
  obtain ⟨a,rfl⟩ : ∃ a, s=a+2 := ⟨s-2,by omega⟩
  let i : Fin (Label.alternating a).width := ⟨j,hjs⟩
  exact (companion_row _ i).jump (show 0 < j by omega)

end
end BinomialPowerSums.HalfBlocks
