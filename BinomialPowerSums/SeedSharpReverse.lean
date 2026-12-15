import BinomialPowerSums.SeedSharpPropagation
import BinomialPowerSums.GeometricObstructionIndicialPropagation

/-!
# The same annihilator for every nonzero restored solution

Given a nonzero restored product in the kernel, flatten the operator and
apply the detection theorem to a linear combination of Bessel vectors.
This gives the equation on the entire restored image, including the seed.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open SeedJetEvaluation SeedPropagation SeedLowerImageContinuation SeedChainKernelContinuation

variable {s d : ℕ}

theorem horizontal_sum {K : Type*} [Field K] {ι α : Type*} [Fintype ι] [Fintype α]
    {A B : Matrix ι ι K} (c : α → K) (H : α → ι → LogSeries K)
    (h : ∀ a, Horizontal A B (H a)) :
    Horizontal A B (fun i => ∑ a, c a • H a i) := by
  intro i
  change delta (∑ a, c a • H a i) =
    ∑ j, (A j i • (∑ a, c a • H a j) + B j i • move (∑ a, c a • H a j))
  have he (a : α) : delta (H a i) = ∑ j, (A j i • H a j + B j i • move (H a j)) :=
    h a i
  rw [map_sum]
  simp only [map_smul,he,Finset.smul_sum,smul_add,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_comm (c a) (A j i),smul_comm (c a) (B j i)]

theorem vector_of_product {K : Type*} [Field K] [CharZero K] (ε : K) (v : Space K (s+1)) :
    ∃ H : Pair.Index s → LogSeries K,
      Horizontal (Pair.raise s ε) (Pair.wrap s ε) H ∧ H (0,0) = productMap (s+1) ε v := by
  let F (a : Fin (s+1)) (i : Pair.Index s) := ∑ b, v a b • Pair.vector ε a b i
  have hF (a) : Horizontal (Pair.raise s ε) (Pair.wrap s ε) (F a) :=
    horizontal_sum (v a) (Pair.vector ε a) (Pair.vector_equation ε a)
  refine ⟨_,horizontal_sum (fun _ => 1) F hF,?_⟩
  simp only [one_smul,F,Pair.vector_zero,productMap_apply]

theorem reverse_product (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (P : Fin (d+1) → ℚ[X]) (v : Space ℚ (s+1))
    (hne : restore (s+1) (productMap (s+1) ε v) ≠ 0)
    (hp : applyOperator P (restore (s+1) (productMap (s+1) ε v)) = 0) :
    applyOperator (flatten (s+1) P) (primitive (s+1) ε 0) = 0 := by
  obtain ⟨H,hH,he⟩ := vector_of_product ε v
  have hn : H (0,0) ≠ 0 := by
    intro hz
    apply hne
    rw [← he,hz]
    funext n
    simp [restore]
  have hflat : applyOperator (flatten (s+1) P) (H (0,0)) = 0 := by
    apply restore_injective (s+1)
    rw [he,restore_intertwining,hp]
    funext n
    simp [restore,eulerAction]
  have hz := hH.stable.operatorRow_zero (Pair.grading hs ε) (Pair.normal s ε hε)
    (0,0) (Pair.detect_nonzero hs hε hH hn) (flatten (s+1) P)
    ((hH.operator _ _).trans hflat)
  have h0 : Horizontal (Pair.raise s ε) (Pair.wrap s ε)
      (Pair.vector ε (0 : Fin (s+1)) 0) := Pair.vector_equation ε 0 0
  have h := h0.operator (0,0) (flatten (s+1) P)
  rw [hz,map_zero,Pair.vector_zero] at h
  rw [primitive_zero]
  exact h.symm

theorem reverse_equation (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (P : Fin (d+1) → ℚ[X]) (v : Space ℚ (s+1))
    (hne : restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v)) ≠ 0)
    (hp : applyOperator P (restore (s+1)
      (logDerivative^[s+1] (productMap (s+1) ε v))) = 0)
    (u : Space ℚ (s+1)) :
    applyOperator P (restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε u))) = 0 := by
  rw [productMap_iterate] at hne hp
  exact restored_derivatives_solution _ _ _ (on_products hs ε hε _
    (reverse_product hs ε hε P _ hne hp) u)

theorem ordinary_reverse {r : ℕ} (hr : 2 ≤ r) {d : ℕ}
    (P : Fin (d+1) → ℚ[X]) (w : LogSeries ℚ)
    (hw : w ∈ restoredProductSpace r) (hne : w ≠ 0) (hp : applyOperator P w = 0) :
    applyOperator P (restore r (primitive r 1 0)) = 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨v,_,rfl⟩ := (mem_restoredProductSpace_iff _ _).mp hw
  have hk : 0 < symmetricRemaining (s+1) (s+1) (0 : Fin (s+1)) := by
    simp [symmetricRemaining,len]
    omega
  have ht := ((ordinary_log_free_iff s _).mpr
    (Submodule.subset_span (Set.mem_range_self
      (⟨0,hk⟩ : OrdinaryBottom (s+1))))).1
  obtain ⟨u,_,hu⟩ := (mem_restoredProductSpace_iff _ _).mp ht
  have h := reverse_equation (s := s) (by omega) 1 (by norm_num) P v hne hp u
  rw [hu] at h
  exact h

theorem alternating_reverse {r : ℕ} (hr : 2 ≤ r) {d : ℕ}
    (P : Fin (d+1) → ℚ[X]) (w : LogSeries ℚ)
    (hw : w ∈ restoredAlternatingProductSpace r) (hne : w ≠ 0) (hp : applyOperator P w = 0) :
    applyOperator P (restore r (primitive r (-1) 0)) = 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨v,rfl⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp hw
  have hk : 0 < remainingHeights (s+1) (s+1) (0 : Fin (s+1)) := by
    dsimp [remainingHeights,len]
    omega
  have ht := ((alternating_log_free_iff s _).mpr
    (Submodule.subset_span (Set.mem_range_self
      (⟨0,hk⟩ : AlternatingBottom (s+1))))).1
  obtain ⟨u,hu⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp ht
  have h := reverse_equation (s := s) (by omega) (-1) (by norm_num) P v hne hp u
  rw [hu] at h
  exact h

end
end BinomialPowerSums.SeedSharp
