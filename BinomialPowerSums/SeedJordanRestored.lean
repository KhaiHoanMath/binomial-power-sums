import BinomialPowerSums.SeedJordanKernel
import BinomialPowerSums.SeedSharpOrders

/-!
# Monodromy on the restored spaces without a choice of equation

A sharp rational equation exists for both families. Its Euler form
remains nonzero after extension of coefficients to ℂ. Identifying its
full logarithmic kernel gives the block theorem directly on the
restored spaces used for the differential Galois representation.
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial SeedScalarCompatibilityContinuation SeedFactorialContinuation
  SeedScalarProductRankContinuation SeedIndicialBound SeedJetCommon
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {r d : ℕ}

private theorem extend_equation {ε : ℚ} {m : ℕ}
    (Q : Fin (d+1) → ℚ[X]) (hne : Q ≠ 0)
    (ho : ∀ i, (Q i).natDegree ≤ m)
    (hf : applyOperator Q (seed r ε) = 0) :
    ∃ P : Fin (d+1) → ℂ[X], P ≠ 0 ∧ (∀ i, (P i).natDegree ≤ m) ∧
      applyOperator P (seed r (ε : ℂ)) = 0 := by
  let φ := Rat.castHom ℂ
  refine ⟨fun i => (Q i).map φ, ?_, fun i => (natDegree_map_le.trans (ho i)), ?_⟩
  · intro h
    apply hne
    funext i
    apply Polynomial.map_injective φ φ.injective
    simpa only [Pi.zero_apply, Polynomial.map_zero] using congrFun h i
  · have hs : mapSeries φ (seed r ε) = seed r (ε : ℂ) := mapSeries_restored_primitive φ r ε 0
    rw [← hs]
    have hz : mapSeries φ (applyOperator Q (seed r ε)) = 0 := by
      rw [hf]
      funext n
      exact Polynomial.map_zero φ
    rw [← hz]
    funext n
    simp only [applyOperator,mapSeries,Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold shift
    split
    · simp only [eulerAction,polynomial_map_action,Polynomial.map_comp,Polynomial.map_add,
        Polynomial.map_X,Polynomial.map_C,map_natCast φ,mapSeries]
    · exact (Polynomial.map_zero φ).symm

theorem ordinary_euler_exists (hr : 2 ≤ r) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℂ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ (r+1)^2/8) ∧
      applyOperator Q (seed r 1) = 0 := by
  obtain ⟨R, hR, ha⟩ := (SeedSharp.ordinary_least r hr).1
  obtain ⟨d,Q,hQ,ho,ht⟩ := SeedEulerTransfer.ordinary_of_ne R hR
  have hf : applyOperator Q (seed r 1) = 0 := by
    rw [seed, ← SeedSharp.ordinary_input]
    exact (ht _).mp ha
  exact ⟨d, by simpa only [Rat.cast_one] using extend_equation Q hQ ho hf⟩

theorem alternating_euler_exists (hr : 2 ≤ r) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℂ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ r^2/4) ∧
      applyOperator Q (seed r (-1)) = 0 := by
  obtain ⟨R, hR, ha⟩ := (SeedSharp.alternating_least r hr).1
  obtain ⟨d,Q,hQ,ho,ht⟩ := SeedEulerTransfer.alternating_of_ne R hR
  have hf : applyOperator Q (seed r (-1)) = 0 := by
    rw [seed, ← SeedSharp.alternating_input]
    exact (ht _).mp ha
  exact ⟨d, by simpa only [Rat.cast_one, Rat.cast_neg] using extend_equation Q hQ ho hf⟩

theorem ordinary_restored (hr : 2 ≤ r) {c : ℂ} (hc : c ≠ 0) :
    HasBlocks (restoredProductSpace r) (turn 1 c) (@ordinaryHeight r) (fun _ => 1) := by
  obtain ⟨d,Q,hQ,ho,hf⟩ := ordinary_euler_exists hr
  rw [← ordinary_kernel hr Q hQ ho hf]
  exact ordinary_blocks hr hc Q hQ ho hf

theorem alternating_restored (hr : 2 ≤ r) {c : ℂ} (hc : c ≠ 0) :
    HasBlocks (restoredAlternatingProductSpace r) (turn (-1) c) (@alternatingHeight r)
      (fun j => (-1 : ℂ) ^ j.val) := by
  obtain ⟨d,Q,hQ,ho,hf⟩ := alternating_euler_exists hr
  rw [← alternating_kernel hr Q hQ ho hf]
  exact alternating_blocks hr hc Q hQ ho hf

end
end BinomialPowerSums.SeedJordan
