import BinomialPowerSums.SeedJetRelations
import BinomialPowerSums.SeedPropagationVector
import BinomialPowerSums.GeometricObstructionIndicial
import BinomialPowerSums.SeedAlternatingTaylorContinuation

/-!
# Every seed equation propagates to the restored product space

After flattening an Euler operator, vanishing on the initial Bessel product
forces its polynomial jet row to vanish. Apply the same row to every pair
of Frobenius vectors, then restore the factorials on the image of logarithmic
differentiation.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open SeedPropagation

theorem primitive_zero (r : ℕ) (ε : ℚ) :
    primitive r ε 0 = convolution (basisSeries r 1 0) (basisSeries r ε 0) := by
  simp [primitive]

variable {s d : ℕ}

theorem on_basis (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X]) (h : applyOperator Q (primitive (s+1) ε 0) = 0)
    (a b : Fin (s+1)) :
    applyOperator Q (convolution (basisSeries (s+1) 1 a.val)
      (basisSeries (s+1) ε b.val)) = 0 := by
  rw [primitive_zero] at h
  have h0 : applyOperator Q (Pair.vector ε (0 : Fin (s+1)) 0 (0,0)) = 0 := by
    rw [Pair.vector_zero]
    exact h
  rw [← Pair.vector_zero]
  exact SeedJetEvaluation.propagate (Pair.grading hs ε) (Pair.normal s ε hε)
    (Pair.vector_equation ε 0 0) (0,0) (Pair.vector_initial s ε) Q h0
    (Pair.vector_equation ε a b)

theorem on_products (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X]) (h : applyOperator Q (primitive (s+1) ε 0) = 0)
    (v : Space ℚ (s+1)) :
    applyOperator Q (productMap (s+1) ε v) = 0 := by
  change productMap (s+1) ε v ∈ solutionSpace Q
  rw [productMap_apply]
  refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  exact Submodule.smul_mem _ _ (on_basis hs ε hε Q h a b)

/-- Propagation for either sign at every exponent at least two. -/
theorem restored_equation (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0)
    (v : Space ℚ (s+1)) :
    applyOperator Q (restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v))) = 0 := by
  apply restored_derivatives_solution
  apply on_products hs ε hε
  apply restore_injective (s+1)
  rw [restore_intertwining,h]
  funext n
  simp [restore,eulerAction]

theorem ordinary_inclusion (hs : 0 < s) (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (1 : ℚ) 0)) = 0) :
    restoredProductSpace (s+1) ≤ solutionSpace Q := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := (mem_restoredProductSpace_iff _ _).mp hf
  exact restored_equation hs 1 (by norm_num) Q h v

theorem alternating_inclusion (hs : 0 < s) (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (-1 : ℚ) 0)) = 0) :
    restoredAlternatingProductSpace (s+1) ≤ solutionSpace Q := by
  intro f hf
  obtain ⟨v,rfl⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp hf
  exact restored_equation hs (-1) (by norm_num) Q h v

end
end BinomialPowerSums.SeedSharp
