import BinomialPowerSums.UnipotentChainPowers
import BinomialPowerSums.FifthSolutionAutomorphisms

/-!
# Indecomposability under every positive power of the actual origin turn

The certified origin matrix has one unipotent block of length four.
Every positive power retains this full block. Two nonzero complex
subspaces stable under the same such power must therefore intersect.
This is a statement about the actual differential automorphism
representation, and does not assume its full Galois image.
-/

namespace BinomialPowerSums.FifthSolutionField

noncomputable section
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

/-- The actual origin action on the constant coordinate space. -/
def originLinear : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  Matrix.toLinAlgEquiv' (actionMatrix originTurn)

theorem actionMatrix_pow (σ : Automorphism) (m : ℕ) :
    actionMatrix (σ^m) = (actionMatrix σ)^m := by
  induction m with
  | zero => exact actionMatrix_one
  | succ m ih => rw [pow_succ,actionMatrix_mul,ih,pow_succ]

theorem originLinear_nilpotency :
    (originLinear-1)^4 = 0 ∧ (originLinear-1)^3 ≠ 0 := by
  let e : Matrix (Fin 4) (Fin 4) ℂ ≃ₐ[ℂ] ((Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) :=
    Matrix.toLinAlgEquiv'
  have he : e (actionMatrix originTurn) = originLinear := rfl
  constructor
  · have h := congrArg e origin_variation_nilpotency.1
    simpa only [map_pow,map_sub,map_one,map_zero,he] using h
  · intro h
    apply origin_variation_nilpotency.2
    apply e.injective
    simpa only [map_pow,map_sub,map_one,map_zero,he] using h

theorem originLinear_power_apply (m : ℕ) (v : Fin 4 → ℂ) :
    (originLinear^m) v = actionMatrix (originTurn^m) *ᵥ v := by
  rw [actionMatrix_pow]
  change (Matrix.toLinAlgEquiv' (actionMatrix originTurn)^m) v = _
  rw [← map_pow,Matrix.toLinAlgEquiv'_apply]

/-- Every positive power of the actual origin turn has a full cyclic
unipotent vector on its four-dimensional constant representation. -/
theorem origin_power_full_chain (m : ℕ) (hm : 0 < m) :
    ∃ v : Fin 4 → ℂ,
      (((originLinear^m)-1)^(4 : ℕ)) v = 0 ∧
      (((originLinear^m)-1)^(3 : ℕ)) v ≠ 0 ∧
      Submodule.span ℂ (Set.range
        (fun i : Fin 4 => (((originLinear^m)-1)^i.val) v)) = ⊤ := by
  have hex : ∃ v : Fin 4 → ℂ, ((originLinear-1)^(3 : ℕ)) v ≠ 0 := by
    by_contra h
    apply originLinear_nilpotency.2
    apply LinearMap.ext
    intro v
    change ((originLinear-1)^(3 : ℕ)) v = 0
    exact not_ne_iff.mp ((not_exists.mp h) v)
  obtain ⟨v,hv⟩ := hex
  have hz : ((originLinear-1)^(4 : ℕ)) v = 0 := by rw [originLinear_nilpotency.1]; rfl
  exact ⟨v,NilpotentChain.power_zero hz m,
    NilpotentChain.power_top_ne_zero hz hv hm,
    NilpotentChain.power_chain_span originLinear 3 v (by simp) hz hv m hm⟩

/-- Disjoint subspaces stable under a common positive power of the actual
origin differential automorphism cannot both be nonzero. -/
theorem origin_power_disjoint_invariant (m : ℕ) (hm : 0 < m)
    (S U : Submodule ℂ (Fin 4 → ℂ))
    (hS : ∀ v ∈ S, actionMatrix (originTurn^m) *ᵥ v ∈ S)
    (hU : ∀ v ∈ U, actionMatrix (originTurn^m) *ᵥ v ∈ U)
    (hdisj : S ⊓ U = ⊥) : S = ⊥ ∨ U = ⊥ := by
  obtain ⟨v,hz,hn,hs⟩ := origin_power_full_chain m hm
  apply NilpotentChain.disjoint_invariant ((originLinear^m)-1) 3 v hz hn hs S U
  · intro x hx
    change (originLinear^m) x - x ∈ S
    rw [originLinear_power_apply]
    exact S.sub_mem (hS x hx) hx
  · intro x hx
    change (originLinear^m) x - x ∈ U
    rw [originLinear_power_apply]
    exact U.sub_mem (hU x hx) hx
  · exact hdisj

/-- The actual origin turn cannot permute a nontrivial finite system of
pairwise disjoint nonzero constant subspaces. -/
theorem origin_no_finite_permutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule ℂ (Fin 4 → ℂ)) (p : Equiv.Perm ι)
    (hT : ∀ i v, v ∈ S i → actionMatrix originTurn *ᵥ v ∈ S (p i))
    (hdisj : ∀ i j, i ≠ j → S i ⊓ S j = ⊥)
    (hS : ∀ i, S i ≠ ⊥) : Subsingleton ι := by
  obtain ⟨v,hz,hn,_⟩ := origin_power_full_chain 1 (by decide)
  simp only [pow_one] at hz hn
  apply NilpotentChain.finite_permutation_subsingleton originLinear 3 v
    (by simp) hz hn S p
  · intro i x hx
    exact hT i x hx
  · exact hdisj
  · exact hS

/-- Any finite pairwise disjoint system of nonzero subspaces permuted by
all actual differential automorphisms consists of at most one subspace.
Irreducibility of the entire representation remains a separate statement. -/
theorem no_finite_block_system {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule ℂ (Fin 4 → ℂ))
    (hperm : ∀ σ : Automorphism, ∃ p : Equiv.Perm ι,
      ∀ i v, v ∈ S i → actionMatrix σ *ᵥ v ∈ S (p i))
    (hdisj : ∀ i j, i ≠ j → S i ⊓ S j = ⊥)
    (hS : ∀ i, S i ≠ ⊥) : Subsingleton ι := by
  obtain ⟨p,hp⟩ := hperm originTurn
  exact origin_no_finite_permutation S p hp hdisj hS

end
end BinomialPowerSums.FifthSolutionField
