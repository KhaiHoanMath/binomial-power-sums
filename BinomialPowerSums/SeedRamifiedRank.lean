import BinomialPowerSums.SeedRamifiedRational
import BinomialPowerSums.SeedRamifiedEquivalence

/-! # A uniform logarithmic degree bound from the module rank

In a ramified logarithm field, the variation chain at any one vector
gives independent horizontal functionals until the first zero.
Its length is bounded by the rank of the module. In particular the
existence of a full system implies a uniform monodromy bound.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Formal

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

variable [Algebra QK E] [Differential E]
  {V : Type} [AddCommGroup V] [Module QK V] [FiniteDimensional QK V] {D : Connection QK V}
  {σ : E ≃ₐ[QK] E} (h : IsCover he hc)
  (hfix : ∀ a : L, σ (coefficient a) = coefficient a)
  (ht : σ logarithm = logarithm + 1) (hd : ∀ y : E, (σ y)′ = σ y′)

include h hfix ht hd in
theorem variation_nil (f : V →ₗ[QK] E) (hf : D.IsSolution f) (v : V) :
    ∃ k, (variation σ)^[k] (f v) = 0 := by
  obtain ⟨p,hp⟩ := solution_polynomial h hfix ht hd f hf v
  let a (i : ℕ) := coefficient (p.coeff i)
  have heq : inc p = ∑ i ∈ Finset.range (p.natDegree+1), a i * logarithm^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    rfl
  refine ⟨p.natDegree+1,?_⟩
  rw [hp,heq,Function.iterate_succ_apply',
    variation_log_series ht a p.natDegree (fun i _ => hfix _),variation,map_mul,
    show σ (a p.natDegree) = a p.natDegree from hfix _,map_natCast,sub_self]

omit [FiniteDimensional QK V] in
private def delta (σ : E ≃ₐ[QK] E) (f : V →ₗ[QK] E) : V →ₗ[QK] E :=
  σ.toLinearMap.comp f - f

omit [FiniteDimensional QK V] [Differential E] in
private theorem delta_apply (σ : E ≃ₐ[QK] E) (f : V →ₗ[QK] E) (v : V) (k : ℕ) :
    ((delta σ)^[k] f) v = (variation σ)^[k] (f v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    rfl

omit [FiniteDimensional QK V] in
include hd in
private theorem delta_horizontal (f : V →ₗ[QK] E) (hf : D.IsSolution f) (k : ℕ) :
    D.IsSolution ((delta σ)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro v
    let g := (delta σ)^[k] f
    change (σ (g v) - g v)′ = σ (g (D.deriv v)) - g (D.deriv v)
    rw [map_sub,hd,show (g v)′ = g (D.deriv v) from ih v]

include h hfix ht hd in
theorem variation_rank (f : V →ₗ[QK] E) (hf : D.IsSolution f) (v : V) :
    (variation σ)^[Module.finrank QK V] (f v) = 0 := by
  classical
  have hv := variation_nil h hfix ht hd f hf v
  have hz := Nat.find_spec hv
  have hle : Nat.find hv ≤ Module.finrank QK V := by
    cases hq : Nat.find hv with
    | zero => exact Nat.zero_le _
    | succ q =>
      have hn : (variation σ)^[q] (f v) ≠ 0 := Nat.find_min hv (by omega)
      rw [hq] at hz
      have hscalar (a : ℂ) : σ (algebraMap ℂ E a) = algebraMap ℂ E a := by
        rw [IsScalarTower.algebraMap_apply ℂ L E]
        exact hfix _
      let T : E →ₗ[ℂ] E := {
        toFun := variation σ
        map_add' := by intro y w; rw [variation,map_add,variation,variation]; abel
        map_smul' := by
          intro c y
          rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,variation,map_mul,hscalar,
            variation,mul_sub] }
      let u (i : Fin (q+1)) := (delta σ)^[i.val] f
      have hi : LinearIndependent ℂ (fun i => u i v) := by
        have hT : (T : E → E) = variation σ := rfl
        have hli := FrobeniusVariations.nilpotent_chain_independent T q (f v)
          (by simpa only [Module.End.pow_apply,hT] using hz)
          (by simpa only [Module.End.pow_apply,hT] using hn)
        simpa only [u,delta_apply,Module.End.pow_apply,hT] using hli
      have hli : LinearIndependent E u :=
        independent_of_values (fun i => delta_horizontal hd f hf i.val) h.constants v hi
      simpa only [Fintype.card_fin,Module.finrank_linearMap_self] using hli.fintype_card_le_finrank
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hle
  rw [hl,add_comm,Function.iterate_add_apply,hz,Function.iterate_fixed (variation_zero _)]

end
end BinomialPowerSums.GeometricObstruction.Ramified.Formal

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PeriodSubquotient RelativePeriodAlgebra
open scoped RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "QK" => RatFunc ℚ
variable {e : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V}

/-- The horizontal functionals span the scalar dual over the indicated
cover, with no condition on the logarithmic turn in this definition. -/
def FullAt (he : 0 < e) (D : Connection QK V) : Prop :=
  letI := Standard.algebra he
  letI := Standard.differential he
  D.FullSolutions LogField

theorem fullAt_iff [FiniteDimensional QK V] :
    FullAt he D ↔ LocalMonodromyAt he D (Module.finrank QK V) := by
  let := Standard.algebra he
  let := Standard.differential he
  refine ⟨fun hf => ⟨hf,1,by decide,?_⟩,fun h => h.1⟩
  rw [pow_one]
  exact Formal.variation_rank (Standard.cover he) (FormalLog.turn_coefficient L)
    (FormalLog.turn_log L) (Standard.turn_differential he)

end
end BinomialPowerSums.GeometricObstruction.Ramified
