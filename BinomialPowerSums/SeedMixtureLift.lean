import BinomialPowerSums.SeedMixtureGerms
import BinomialPowerSums.SeedMixtureOrder

/-!
# Passing from inhomogeneous to homogeneous differential order

The projection of a cyclic differential subspace to the quotient by
ℂ(z) has kernel of dimension zero or one. In the first case the inverse
on the image is a horizontal section. In the second case the cyclic
space contains the constant 1.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets DifferentialBound
open scoped RatFunc LaurentSeries Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

abbrev fullSpan (u : ℕ → ℚ) := ComplexSeed.ambient.cyclic (series u)

abbrev projection (u : ℕ → ℚ) : fullSpan u →ₗ[K] (L ⧸ ground) :=
  ground.mkQ.comp (fullSpan u).subtype

theorem projection_range (u : ℕ → ℚ) :
    LinearMap.range (projection u) = reducedConnection.cyclic (ground.mkQ (series u)) := by
  rw [projection,LinearMap.range_comp,Submodule.range_subtype]
  exact cyclic_map _ _ _ (ComplexSeed.ambient.horizontal_quotient _ ground_stable) _

theorem projection_injective (u : ℕ → ℚ) (h : (1 : L) ∉ fullSpan u) :
    Function.Injective (projection u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hm : x.val ∈ (⊥ : IntermediateField K L) :=
    (Submodule.Quotient.mk_eq_zero ground).mp hx
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hm
  by_cases hb0 : b = 0
  · exact Subtype.ext (by rw [← hb,hb0,map_zero]; rfl)
  · exfalso
    apply h
    apply (Submodule.smul_mem_iff _ hb0).mp
    rw [Algebra.smul_def,mul_one,hb]
    exact x.prop

theorem projection_kernel (u : ℕ → ℚ) (h : (1 : L) ∈ fullSpan u) :
    LinearMap.ker (projection u) = Submodule.span K {(⟨1,h⟩ : fullSpan u)} := by
  apply le_antisymm
  · intro x hx
    have hm : x.val ∈ (⊥ : IntermediateField K L) :=
      (Submodule.Quotient.mk_eq_zero ground).mp (LinearMap.mem_ker.mp hx)
    obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp hm
    refine Submodule.mem_span_singleton.mpr ⟨b,Subtype.ext ?_⟩
    change b • (1 : L) = x.val
    rw [Algebra.smul_def,mul_one,hb]
  · rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero ground).mpr ground_one

private theorem rank_kernel {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (p : V →ₗ[F] W) [Module.Finite F (LinearMap.range p)]
    {n : ℕ} (h : Module.Finite F (LinearMap.ker p) ∧ Module.finrank F (LinearMap.ker p) = n) :
    Module.Finite F V ∧ Module.finrank F V = Module.finrank F (LinearMap.range p) + n := by
  have hk := h.1
  have hq : Module.Finite F (V ⧸ LinearMap.ker p) := Module.Finite.equiv p.quotKerEquivRange.symm
  have hh := Module.Finite.of_submodule_quotient (LinearMap.ker p)
  exact ⟨hh,by rw [← p.finrank_range_add_finrank_ker,h.2]⟩

private theorem ker_bot {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (p : V →ₗ[F] W) (h : Function.Injective p) :
    Module.Finite F (LinearMap.ker p) ∧ Module.finrank F (LinearMap.ker p) = 0 := by
  rw [LinearMap.ker_eq_bot.mpr h]
  exact ⟨inferInstance,finrank_bot _ _⟩

private theorem ker_one {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (p : V →ₗ[F] W)
    (v : V) (hv : v ≠ 0) (h : LinearMap.ker p = Submodule.span F {v}) :
    Module.Finite F (LinearMap.ker p) ∧ Module.finrank F (LinearMap.ker p) = 1 := by
  rw [h]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_singleton _),finrank_span_singleton hv⟩

theorem projection_rank (u : ℕ → ℚ)
    [Module.Finite K (reducedConnection.cyclic (ground.mkQ (series u)))] :
    Module.Finite K (fullSpan u) ∧
    Module.finrank K (fullSpan u) =
      Module.finrank K (reducedConnection.cyclic (ground.mkQ (series u))) +
      if (1 : L) ∈ fullSpan u then 1 else 0 := by
  have hr : Module.Finite K (LinearMap.range (projection u)) := by
    rw [projection_range]
    infer_instance
  rw [← projection_range]
  apply rank_kernel (F := RatFunc ℂ) (V := ↥(fullSpan u)) (W := L ⧸ ground) (projection u)
  split
  · rename_i h
    exact ker_one (F := RatFunc ℂ) (V := ↥(fullSpan u)) (W := L ⧸ ground)
      (projection u) ⟨1,h⟩ (fun hz => one_ne_zero (show (1 : L) = 0 from congrArg Subtype.val hz))
      (projection_kernel u h)
  · rename_i h
    exact ker_bot (F := RatFunc ℂ) (V := ↥(fullSpan u)) (W := L ⧸ ground) (projection u)
      (projection_injective u h)

theorem full_order (u : ℕ → ℚ) [Module.Finite K (fullSpan u)] :
    IsLeast {k | HasComplexOrderAtMost k (PowerSeries.mk u)} (Module.finrank K (fullSpan u)) := by
  have he : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk u) =
      PowerSeries.mk (fun n => (u n : ℂ)) := by ext; simp
  have hd (n : ℕ) : (ComplexSeed.ambient.deriv^[n]) (series u) = jet u n :=
    ComplexSeed.iterate_jet (fun j => (u j : ℂ)) n
  have ht := least_order ComplexSeed.ambient (series u)
  simp_rw [DependentAt,hd] at ht
  simp_rw [HasComplexOrderAtMost,he]
  exact ht

end
end BinomialPowerSums.SeedMixture
