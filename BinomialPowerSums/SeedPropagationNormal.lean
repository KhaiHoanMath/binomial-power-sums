import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Invariant subspaces of a normal matrix over an ordered field

For the explicit projection onto a subspace use its Gram matrix.
If the subspace is invariant and the matrix is normal, the commutator
with this projection has squared Frobenius norm zero. This proof works
over the rationals, without passing to an algebraic closure.
-/

namespace BinomialPowerSums.SeedPropagation

open Matrix Finset Module
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem trace_zero (Q : Matrix ι ι K) (h : (Q * Qᵀ).trace = 0) : Q = 0 := by
  have hp (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ (Q * Qᵀ) i i := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg _
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg hp).mp h i (mem_univ _)
  have hz : Q i ⬝ᵥ Q i = 0 := hi
  exact congrFun (dotProduct_self_eq_zero.mp hz) j

theorem projection_commutes (P M : Matrix ι ι K) (hs : Pᵀ = P) (hp : P * P = P)
    (hn : M * Mᵀ = Mᵀ * M) (hc : P * M * P = M * P) : P * M = M * P := by
  have hc' : P * Mᵀ * P = P * Mᵀ := by
    have ht := congrArg Matrix.transpose hc
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hs,
      ← Matrix.mul_assoc] at ht
    exact ht
  apply sub_eq_zero.mp
  apply trace_zero
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hs,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have h₁ : P * M * (P * Mᵀ) = M * P * Mᵀ := by rw [← Matrix.mul_assoc, hc]
  have h₂ : M * P * (Mᵀ * P) = M * P * Mᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hc', Matrix.mul_assoc]
  have h₃ : M * P * (P * Mᵀ) = M * P * Mᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hp, Matrix.mul_assoc]
  rw [h₁, h₂, h₃, sub_self, sub_zero, Matrix.trace_sub,
    Matrix.mul_assoc, ← Matrix.mul_assoc M, hn,
    Matrix.trace_mul_comm P, Matrix.mul_assoc, hp]
  rw [Matrix.mul_assoc Mᵀ, Matrix.trace_mul_comm Mᵀ]
  exact sub_self _

/-- A symmetric projection with the specified image, constructed
over the base field even when the basis cannot be normalized there. -/
theorem exists_projection (U : Submodule K (ι → K)) :
    ∃ P : Matrix ι ι K, Pᵀ = P ∧ (∀ v, P *ᵥ v ∈ U) ∧ ∀ v ∈ U, P *ᵥ v = v := by
  classical
  let b := Module.finBasis K U
  let E : Matrix ι (Fin (finrank K U)) K := Matrix.of fun i j => (b j).val i
  have hi : LinearIndependent K E.col :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hu : IsUnit (Eᵀ * E).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Eᵀ * E).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr hi
  let P := E * (Eᵀ * E)⁻¹ * Eᵀ
  have he : P * E = E := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hsum (v : Fin (finrank K U) → K) :
      E *ᵥ v = ∑ i, v i • (b i).val := by
    funext k
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · intro v
    unfold P
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsum]
    exact U.sum_mem fun j _ => U.smul_mem _ (b j).prop
  · intro v hv
    let w := (⟨v, hv⟩ : U)
    have hw : E *ᵥ (fun i => b.repr w i) = v := by
      rw [hsum]
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg U.subtype (b.sum_repr w)
    rw [← hw, Matrix.mulVec_mulVec, he]

/-- Every invariant subspace of a finite normal matrix is also invariant
under its transpose. -/
theorem transpose_invariant {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M)
    (U : Submodule K (ι → K)) (hU : ∀ v ∈ U, M *ᵥ v ∈ U) (v : ι → K) (hv : v ∈ U) :
    Mᵀ *ᵥ v ∈ U := by
  obtain ⟨P, hs, hm, hf⟩ := exists_projection U
  have hp : P * P = P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, hf _ (hm x)]
  have hc : P * M * P = M * P := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf _ (hU _ (hm x))]
  have he := congrArg Matrix.transpose (projection_commutes P M hs hp hn hc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hs] at he
  have hz := hm (Mᵀ *ᵥ v)
  rw [Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hf _ hv] at hz
  exact hz

end
end BinomialPowerSums.SeedPropagation
