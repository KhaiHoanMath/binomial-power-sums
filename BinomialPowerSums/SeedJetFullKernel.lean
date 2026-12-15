import BinomialPowerSums.SeedJetComplex

/-!
# Full formal logarithmic kernels in complex Euler normal form

Every nonzero operator of seed order annihilating the seed has exactly
the restored product space as its kernel in ℂ[log x][[x]]. The signed
Taylor solutions use the even part before descent.
-/

namespace BinomialPowerSums.SeedJetCommon

open Polynomial Companions SeedFactorialContinuation SeedIndicialBound
  SeedScalarProductRankContinuation SeedScalarTaylorContinuation SeedScalarCompatibilityContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {r d : ℕ}

theorem ordinary_seed (r : ℕ) :
    seed r (1 : ℂ) = constantSeries (fun n => ((ordinary r n : ℚ) : ℂ)) := by
  funext n
  simpa only [Nat.mul_zero,ordinaryCompanion_zero,seed,constantSeries_apply]
    using (restore_ordinary_primitive (K := ℂ) r 0 n)

theorem signed_seed (r : ℕ) :
    evenPullback (seed r (-1 : ℂ)) =
      constantSeries (fun n => ((alternating r n : ℚ) : ℂ)) ∧
      seed r (-1 : ℂ) ∈ evenXSpace := by
  refine ⟨?_,even_primitive_mem_evenXSpace r 0⟩
  simpa only [Nat.mul_zero,alternatingCompanion_zero,seed]
    using (evenPullback_even_primitive (K := ℂ) r 0)

theorem ordinary_kernel (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ (r+1)^2/8)
    (h : applyOperator Q (seed r 1) = 0) :
    solutionSpace Q = restoredProductSpace r := by
  symm
  apply SeedIndicialBound.eq_of_le hne ho ((complex_ordinary r hr).1.forward Q h)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact restoredProductSpace_finrank s

theorem alternating_kernel (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ r^2/4)
    (h : applyOperator Q (seed r (-1)) = 0) :
    solutionSpace Q = restoredAlternatingProductSpace r := by
  symm
  apply SeedIndicialBound.eq_of_le hne ho ((complex_alternating r hr).1.forward Q h)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact restoredAlternatingProductSpace_finrank s

theorem ordinary_complex_taylor (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ (r+1)^2/8)
    (h : applyOperator Q (seed r 1) = 0) (u : ℕ → ℂ) :
    applyOperator Q (constantSeries u) = 0 ↔
      ∃ c : Fin ((r+2)/4) → ℂ,
        ∀ n, u n = ∑ j, c j * (ordinaryCompanion r j.val n : ℂ) := by
  change constantSeries u ∈ solutionSpace Q ↔ _
  rw [ordinary_kernel hr Q hne ho h]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ordinary_taylor_iff s u

theorem alternating_complex_taylor (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ r^2/4)
    (h : applyOperator Q (seed r (-1)) = 0) (u : ℕ → ℂ) :
    (∃ g : LogSeries ℂ, applyOperator Q g = 0 ∧ logDerivative g = 0 ∧
      (∀ n, g (2*n+1) = 0) ∧ evenPullback g = constantSeries u) ↔
      ∃ c : Fin ((r+2)/4) → ℂ,
        ∀ n, u n = ∑ j, c j * (alternatingCompanion r j.val n : ℂ) := by
  change (∃ g : LogSeries ℂ, g ∈ solutionSpace Q ∧ logDerivative g = 0 ∧
      (∀ n, g (2*n+1) = 0) ∧ evenPullback g = constantSeries u) ↔ _
  rw [alternating_kernel hr Q hne ho h,← mem_alternatingTaylorDescent_iff]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact alternating_taylor_iff s u

end
end BinomialPowerSums.SeedJetCommon
