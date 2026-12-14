import BinomialPowerSums.AutomorphismConstantDescent
import Mathlib.FieldTheory.LinearDisjoint

/-!
# Linear disjointness from compatible automorphism lifts

If the common fixed field of a family of automorphisms is the base,
then any field fixed by compatible lifts of that family is linearly
disjoint from the original field. The proof descends a minimal linear
relation to coefficients in the common fixed field.
-/

namespace BinomialPowerSums.FixedFieldLinearDisjoint

open AutomorphismConstants
noncomputable section
variable {K F S I Γ : Type*} [Field K] [Field F] [Field S]
  [Algebra K F] [Algebra K S] [Algebra F S] [IsScalarTower K F S]

/-- A fixed family that is independent over the common fixed field
remains independent after adjoining the original automorphism field. -/
theorem linearIndependent_of_lifts (σ : Γ → F ≃ₐ[K] F)
    (hfixed : ∀ a : F, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K F c)
    (v : I → S) (hv : LinearIndependent K v)
    (hlift : ∀ g, ∃ τ : S ≃ₐ[K] S,
      (∀ a : F, τ (algebraMap F S a) = algebraMap F S (σ g a)) ∧
      ∀ i, τ (v i) = v i) : LinearIndependent F v := by
  classical
  let W := LinearMap.ker (Finsupp.linearCombination F v)
  have hW : ∀ g w, w ∈ W → coefficientAction (σ g) w ∈ W := by
    intro g w hw
    obtain ⟨τ,hτ,hvτ⟩ := hlift g
    change Finsupp.linearCombination F v (coefficientAction (σ g) w) = 0
    change Finsupp.linearCombination F v w = 0 at hw
    have he : Finsupp.linearCombination F v (coefficientAction (σ g) w) =
        τ (Finsupp.linearCombination F v w) := by
      simp only [Finsupp.linearCombination_apply,coefficientAction]
      rw [Finsupp.sum_mapRange_index (h := fun i a => a • v i)
        (fun i => zero_smul F (v i))]
      simp only [Finsupp.sum,map_sum,Algebra.smul_def,map_mul,hτ,hvτ]
    rw [he,hw,map_zero]
  apply linearIndependent_iff.mpr
  intro w hw
  by_contra hwn
  obtain ⟨u,i,hu,hfu,_,hui⟩ := exists_fixed_supported σ W hW w hw hwn
  have hbase (j : I) : ∃ c : K, u j = algebraMap K F c :=
    hfixed (u j) (fun g => congrArg (fun f : I →₀ F => f j) (hfu g))
  choose c hc using hbase
  have hs : ∑ j ∈ u.support, c j • v j = 0 := by
    change Finsupp.linearCombination F v u = 0 at hu
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at hu
    convert hu using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hc]
    exact (IsScalarTower.algebraMap_smul F (c j) (v j)).symm
  have hi : i ∈ u.support := Finsupp.mem_support_iff.mpr (by rw [hui]; exact one_ne_zero)
  have hci := (linearIndependent_iff'.mp hv) u.support c hs i hi
  have hzero : u i = 0 := by rw [hc,hci,map_zero]
  exact one_ne_zero (hui.symm.trans hzero)

/-- The fixed field of compatible lifts is linearly disjoint from the
original field, without an algebraicity assumption on either field. -/
theorem linearDisjoint_of_lifts (σ : Γ → F ≃ₐ[K] F)
    (hfixed : ∀ a : F, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K F c)
    (B : IntermediateField K S)
    (hlift : ∀ g, ∃ τ : S ≃ₐ[K] S,
      (∀ a : F, τ (algebraMap F S a) = algebraMap F S (σ g a)) ∧
      ∀ x ∈ B, τ x = x) : B.LinearDisjoint F := by
  let b := Module.Free.chooseBasis K B
  apply IntermediateField.LinearDisjoint.of_basis_left b
  apply linearIndependent_of_lifts σ hfixed (B.val ∘ b)
  · exact b.linearIndependent.map' B.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr B.val.injective)
  · intro g
    obtain ⟨τ,hτ,hB⟩ := hlift g
    exact ⟨τ,hτ,fun i => hB _ (b i).property⟩

end
end BinomialPowerSums.FixedFieldLinearDisjoint
