import BinomialPowerSums.SeedJetCommon

/-!
# Irreducibility in polynomial Euler normal form over ordered fields

Every nonzero restored logarithmic solution has the same annihilating
Euler operators. In particular neither seed can satisfy a composition
of two nonzero operators each of order below the seed order.
-/

namespace BinomialPowerSums.SeedJetCommon

open Polynomial SeedFactorialContinuation SeedPropagation SeedJetEvaluation
  SeedScalarProductRankContinuation
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ordered_transfers {s : ℕ} (hs : 0 < s) (ε : K) (hε : ε * ε = 1) :
    Transfers s ε := by
  intro d H G h hh Q hp hG
  have hz := h.stable.operatorRow_zero (Pair.grading hs ε) (Pair.normal s ε hε)
    (0,0) (Pair.detect_nonzero hs hε h hh) Q ((h.operator _ Q).trans hp)
  rw [← hG.operator,hz,map_zero]

theorem ordered_ordinary (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (1 : K)) (restoredProductSpace r) ∧
      NoFactorization (seed r (1 : K)) ((r+1)^2/8) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (1 : K) := ordered_transfers hs (1 : K) (by simp)
  exact ⟨ordinary_common hs ht,ordinary_noFactorization hs ht⟩

theorem ordered_alternating (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (-1 : K)) (restoredAlternatingProductSpace r) ∧
      NoFactorization (seed r (-1 : K)) (r^2/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (-1 : K) := ordered_transfers hs (-1 : K) (by simp)
  exact ⟨alternating_common hs ht,alternating_noFactorization hs ht⟩

end
end BinomialPowerSums.SeedJetCommon
