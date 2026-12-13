import BinomialPowerSums.MiddleConstituent

/-! # Transport of local blocks to a larger solution field

A compatible differential field embedding carries scalar solutions and
every iterated monodromy variation into the larger field. Its injectivity
preserves the nonzero top variation. No existence theorem for a common
solution field or for its monodromy automorphism is assumed here.
-/

namespace BinomialPowerSums.PeriodSubquotient
open scoped Differential

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω]

/-- An embedding intertwining the automorphisms intertwines their differences. -/
theorem map_variation (ι : L →ₐ[K] Ω) (σ : L ≃ₐ[K] L) (τ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ x, ι (σ x) = τ (ι x)) (x : L) :
    ι (variation σ x) = variation τ (ι x) := by
  rw [variation, map_sub, hσ, variation]

/-- Compatibility persists for every iterate of the difference operator. -/
theorem map_variation_iterate (ι : L →ₐ[K] Ω) (σ : L ≃ₐ[K] L)
    (τ : Ω ≃ₐ[K] Ω) (hσ : ∀ x, ι (σ x) = τ (ι x)) (n : ℕ) (x : L) :
    ι ((variation σ)^[n] x) = (variation τ)^[n] (ι x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', map_variation ι σ τ hσ, ih,
      Function.iterate_succ_apply']

namespace Connection

variable [Differential K] [Differential L] [Differential Ω]
  {V : Type*} [AddCommGroup V] [Module K V] {D : Connection K V}

/-- Composition with a differential field embedding preserves a scalar solution. -/
theorem IsSolution.map {f : V →ₗ[K] L} (hf : D.IsSolution f)
    (ι : L →ₐ[K] Ω) (hι : ∀ x, (ι x)′ = ι (x′)) :
    D.IsSolution (ι.toLinearMap.comp f) := by
  intro x
  change (ι (f x))′ = ι (f (D.deriv x))
  rw [hι, hf]

/-- A long block remains long in any compatible larger differential solution field. -/
theorem HasLongBlock.map {σ : L ≃ₐ[K] L} {τ : Ω ≃ₐ[K] Ω} {q : ℕ}
    (h : D.HasLongBlock σ q) (ι : L →ₐ[K] Ω)
    (hι : ∀ x, (ι x)′ = ι (x′)) (hσ : ∀ x, ι (σ x) = τ (ι x)) :
    D.HasLongBlock τ q := by
  obtain ⟨f, hf, x, hz, hne⟩ := h
  refine ⟨ι.toLinearMap.comp f, hf.map ι hι, x, ?_, ?_⟩
  · change (variation τ)^[q + 1] (ι (f x)) = 0
    rw [← map_variation_iterate ι σ τ hσ, hz, map_zero]
  · change (variation τ)^[q] (ι (f x)) ≠ 0
    rw [← map_variation_iterate ι σ τ hσ]
    exact (map_ne_zero_iff ι ι.injective).mpr hne

end Connection
end BinomialPowerSums.PeriodSubquotient
