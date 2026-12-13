import BinomialPowerSums.MiddleConstituent

/-! # Simplicity from a common injective top variation

For a full local system of scalar solutions, every proper stable subspace
has a nonzero horizontal functional vanishing on it. If each such
functional has a nonzero multiple of one injective functional as a top
variation, the stable subspace must be zero. This criterion leaves the
full-solution and common-top hypotheses explicit.
-/
namespace BinomialPowerSums.PeriodSubquotient.Connection
open scoped Differential

variable {K L V : Type*} [Field K] [Differential K]
  [Field L] [Differential L] [Algebra K L]
  [AddCommGroup V] [Module K V] [Nontrivial V]
  {D : Connection K V}

/-- A full local system with a common injective top variation is simple.
The statement is a general criterion, not an assertion that arbitrary
binomial-power modules satisfy its local hypotheses. -/
theorem FullSolutions.simple_of_top_variation (hD : D.FullSolutions L)
    (σ : L ≃ₐ[K] L) (seed : V →ₗ[K] L) (hinj : Function.Injective seed)
    (htop : ∀ f : V →ₗ[K] L, D.IsSolution f → f ≠ 0 →
      ∃ (n : ℕ) (c : L), c ≠ 0 ∧
        ∀ x, (variation σ)^[n] (f x) = c * seed x) : D.Simple := by
  refine ⟨inferInstance, fun S hS => ?_⟩
  by_cases ht : S = ⊤
  · exact Or.inr ht
  left
  obtain ⟨f,hf,hne,hvan⟩ := hD.vanishing hS ht
  obtain ⟨n,c,hc,he⟩ := htop f hf hne
  apply eq_bot_iff.mpr
  intro x hx
  have hfx : f x = 0 := DFunLike.congr_fun hvan ⟨x,hx⟩
  have hz : (variation σ)^[n] (0 : L) = 0 :=
    Function.iterate_fixed (variation_zero σ) n
  have hseed : seed x = 0 := by
    have hh := he x
    rw [hfx,hz] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hc
  change x = 0
  exact hinj (hseed.trans (map_zero seed).symm)

end BinomialPowerSums.PeriodSubquotient.Connection
