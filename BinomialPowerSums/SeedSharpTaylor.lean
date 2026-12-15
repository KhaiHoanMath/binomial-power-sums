import BinomialPowerSums.SeedSharpOrders

/-!
# The canonical homogeneous-solution criterion for every exponent

The indicial bound is attained by the restored products, so the earlier
log-free classifications apply to all rational Taylor solutions.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open DifferentialBound DifferentialEquation
open scoped LaurentSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra


variable {s m : ℕ}

theorem ordinary_formal_solutions (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary (s+1)))
    (hm : m = (s+2)^2/8) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
      ∃ c : Fin ((s+3)/4) → ℚ,
        ∀ n, u n = ∑ j, c j * ordinaryCompanion (s+1) j.val n := by
  obtain ⟨d,Q,hQ,hdeg,hsub,ht⟩ := ordinary_transfer hs R hne hann
  have he := SeedIndicialBound.eq_of_le hQ hdeg hsub
    ((restoredProductSpace_finrank s).trans hm.symm)
  rw [ht,← he,ordinary_taylor_iff]

theorem signed_input_criterion (r : ℕ) (u : ℕ → ℚ) :
    SeedEulerTransfer.evenInput u ∈ restoredAlternatingProductSpace r ↔
      constantSeries u ∈ alternatingTaylorDescent r := by
  rw [mem_alternatingTaylorDescent_iff]
  constructor
  · intro hu
    exact ⟨_,hu,logDerivative_constantSeries _,SeedEulerTransfer.evenInput_odd u,
      SeedEulerTransfer.evenPullback_evenInput u⟩
  · rintro ⟨f,hf,_,he,hg⟩
    rw [SeedEulerTransfer.evenInput_eq he hg]
    exact hf

theorem alternating_formal_solutions (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary (s+1)))
    (hm : m = (s+1)^2/4) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
      ∃ c : Fin ((s+3)/4) → ℚ,
        ∀ n, u n = ∑ j, c j * alternatingCompanion (s+1) j.val n := by
  obtain ⟨d,Q,hQ,hdeg,hsub,ht⟩ := alternating_transfer hs R hne hann
  have he := SeedIndicialBound.eq_of_le hQ hdeg hsub
    ((restoredAlternatingProductSpace_finrank s).trans hm.symm)
  rw [ht,← he,signed_input_criterion,alternating_taylor_iff]

theorem pad_iff {b k q : ℕ} (hk : k = b+1) (hq : k ≤ q)
    (A : ℕ → ℕ → ℚ) (u : ℕ → ℚ) :
    (∃ c : Fin k → ℚ, ∀ n, u n = ∑ j, c j * A j.val n) ↔
      ∃ c : Fin q → ℚ, (∀ j, c j ≠ 0 → j.val ≤ b) ∧
        ∀ n, u n = ∑ j, c j * A j.val n := by
  let e : Fin k → Fin q := Fin.castLE hq
  have hi : Function.Injective e := fun _ _ h =>
    Fin.ext (congrArg (fun x : Fin q => x.val) h)
  have hj (j : Fin q) (h : j ∉ Set.range e) : ¬j.val < k := by
    intro hlt
    exact h ⟨⟨j.val,hlt⟩,rfl⟩
  constructor
  · rintro ⟨c,hc⟩
    let a (j : Fin q) := if h : j.val < k then c ⟨j.val,h⟩ else 0
    refine ⟨a,?_,?_⟩
    · intro j hne
      by_contra h
      exact hne (dif_neg (by omega))
    · intro n
      rw [hc]
      apply Fintype.sum_of_injective e hi
      · intro j hj'
        simp [a,hj j hj']
      · intro i
        simp [a,e]
  · rintro ⟨c,hc,hu⟩
    refine ⟨fun i => c (e i),fun n => ?_⟩
    rw [hu]
    symm
    apply Fintype.sum_of_injective e hi
    · intro j h
      have hz : c j = 0 := by
        by_contra hne
        exact hj j h (by have := hc j hne; omega)
      rw [hz,zero_mul]
    · intro i
      rfl

/-- The full seed-span hypothesis for every minimal ordinary equation. -/
theorem ordinary_seedSolutionSpan {r : ℕ} (hr : 2 ≤ r)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary r))
    (hm : m = (r+1)^2/8) :
    SeedSolutionSpan (fun j : Fin ((r+1)/2) => ordinaryCompanion r j.val)
      R ((r-2)/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  intro u
  rw [ordinary_formal_solutions (s := s) (by omega) R hne hann hm]
  exact pad_iff (by omega) (by omega) (ordinaryCompanion (s+1)) u

/-- The full seed-span hypothesis for every minimal alternating equation. -/
theorem alternating_seedSolutionSpan {r : ℕ} (hr : 2 ≤ r)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary r))
    (hm : m = r^2/4) :
    SeedSolutionSpan (fun j : Fin (r/2) => alternatingCompanion r j.val)
      R ((r-2)/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  intro u
  rw [alternating_formal_solutions (s := s) (by omega) R hne hann hm]
  exact pad_iff (by omega) (by omega) (alternatingCompanion (s+1)) u

end
end BinomialPowerSums.SeedSharp
