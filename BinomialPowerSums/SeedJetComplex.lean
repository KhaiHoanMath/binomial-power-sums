import BinomialPowerSums.SeedJetCommon
import BinomialPowerSums.SeedPropagationComplex

/-!
# Complex Euler operators on the full restored solution spaces

The alternating assertion uses the variable x after z = -x².
-/

namespace BinomialPowerSums.SeedJetCommon

open SeedPropagation SeedScalarProductRankContinuation
noncomputable section

theorem complex_transfers {s : ℕ} (hs : 0 < s) (ε : ℂ) (hε : ε * ε = 1) :
    Transfers s ε := by
  intro d H G h hh Q hp hG
  exact Pair.complex_propagate hs hε h hh Q hp hG

theorem complex_ordinary (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (1 : ℂ)) (restoredProductSpace r) ∧
      NoFactorization (seed r (1 : ℂ)) ((r+1)^2/8) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (1 : ℂ) := complex_transfers hs (1 : ℂ) (by simp)
  exact ⟨ordinary_common hs ht,ordinary_noFactorization hs ht⟩

theorem complex_alternating (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (-1 : ℂ)) (restoredAlternatingProductSpace r) ∧
      NoFactorization (seed r (-1 : ℂ)) (r^2/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (-1 : ℂ) := complex_transfers hs (-1 : ℂ) (by simp)
  exact ⟨alternating_common hs ht,alternating_noFactorization hs ht⟩

end
end BinomialPowerSums.SeedJetCommon
