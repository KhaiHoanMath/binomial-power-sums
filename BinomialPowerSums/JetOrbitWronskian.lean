import BinomialPowerSums.JetOrbitStabilizer

/-!
# Relative independence of initial jets from a classical group

The hypotheses on the coefficient field only require that the
isometries fixing earlier columns lift to field automorphisms. The
result therefore works over the field of all earlier derivatives.
-/

namespace BinomialPowerSums.JetOrbit

open Module OrthogonalClosure SymplecticVectorOrbit
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option maxHeartbeats 650000

variable {K E V : Type} [Field K] [Field E] [Algebra K E] [Algebra ℂ E]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : LinearMap.BilinForm ℂ V) (W : Submodule ℂ V) {x : V}

variable [CharZero K] [Differential E] {d : ℕ} (f : Fin d → V →ₗ[ℂ] E)
  (y : V →ₗ[ℂ] E) (hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c)
  (hi : Function.Injective y) (hf : ∀ i v, f i v = Differential.deriv^[i.val] (y v))

include hc hi hf

omit [FiniteDimensional ℂ V] in
theorem wronskian_test (U : Submodule ℂ V) (hu : d ≤ finrank ℂ U)
    (a : Fin d → E) (ha : ∀ u ∈ U, combination f a u = 0) : ∀ i, a i = 0 := by
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank hu
  have he := hb.map' (y.comp U.subtype)
    (LinearMap.ker_eq_bot.mpr (hi.comp U.subtype_injective))
  apply SeedDual.wronskian hc _ he a
  intro j
  have hj := ha _ (b j).property
  simp only [combination_apply,hf] at hj
  exact hj

theorem symplectic (hn : B.Nondegenerate) (ha : B.IsAlt) (hx : x ∉ W)
    (hl : Lifts B W f K x) (hd : d + finrank ℂ W ≤ finrank ℂ V) :
    AlgebraicIndependent K (fun i => f i x) := by
  apply gradient
  intro P hp
  exact wronskian_test f y hc hi hf (B.orthogonal W)
    (by rw [B.finrank_orthogonal hn]; omega) _ (symplectic_directions B W f hn ha hx hl hp)

theorem orthogonal (hn : B.Nondegenerate) (hs : B.IsSymm) (hx : x ∉ W)
    (hl : Lifts B W f K x) (hd : d + finrank ℂ W + 1 ≤ finrank ℂ V)
    (hb : 2 * (finrank ℂ W + 1) < finrank ℂ V) :
    AlgebraicIndependent K (fun i => f i x) := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ W.zero_mem)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ x)
  rw [finrank_span_singleton hx0] at hh
  apply gradient
  intro P hp
  exact wronskian_test f y hc hi hf (B.orthogonal (W ⊔ ℂ ∙ x))
    (by rw [B.finrank_orthogonal hn]; omega) _
    (orthogonal_directions B W f hn hs hx (by omega) hl hp)

end
end BinomialPowerSums.JetOrbit
