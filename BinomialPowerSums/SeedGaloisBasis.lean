import BinomialPowerSums.SeedGaloisConnection
import BinomialPowerSums.SeedGaloisDescent

/-!
# From scalar solutions to an equivariant horizontal frame

For an n-th order seed connection, n independent scalar solutions in a
differential field with constants ℂ already give a full frame. Acting on
these functionals by a differential field automorphism is the same as
acting on their values at the cyclic vector.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {u : ℕ → ℂ} (hm : Least u n)

variable {F V : Type} [Field F] [Algebra K F] [Algebra ℂ F]
  [Differential F] [AddCommGroup V] [Module ℂ V]

omit [Algebra ℂ F] in
theorem functional_equivariant (σ : automorphisms F) (x : F) (v : Fin n → K) :
    σ.val (functional x v) = functional (σ.val x) v := by
  have he (k : ℕ) : σ.val (Differential.deriv^[k] x) = Differential.deriv^[k] (σ.val x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        ← σ.property,ih]
  simp only [functional,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,he]

variable [DifferentialAlgebra K F]

/-- The horizontal vector evaluated on a general linear combination of jets. -/
def vectorMap (y : V →ₗ[ℂ] F)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ F c) :
    V →ₗ[ℂ] ((Fin n → K) → F) where
  toFun w := functional (y w)
  map_add' w q := by
    funext v
    have he (k : ℕ) (a b : F) : Differential.deriv^[k] (a+b) =
        Differential.deriv^[k] a + Differential.deriv^[k] b := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]
    simp only [Pi.add_apply,map_add,functional,LinearMap.coe_mk,AddHom.coe_mk,he,
      smul_add,Finset.sum_add_distrib]
  map_smul' c w := by
    funext v
    have he (k : ℕ) : Differential.deriv^[k] (c • y w) = c • Differential.deriv^[k] (y w) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,Algebra.smul_def,
          Derivation.leibniz,(hc _).mpr ⟨c,rfl⟩,smul_zero,add_zero,smul_eq_mul]
        rw [Algebra.smul_def]
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,functional,
      LinearMap.coe_mk,AddHom.coe_mk,he,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

def makeFrame (hn : 0 < n) (b : Module.Basis (Fin n) ℂ V) (y : V →ₗ[ℂ] F)
    (hi : Function.Injective y)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ F c)
    (he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K F (R i) * Differential.deriv^[i.val] (y w)) = 0) :
    Frame n F where
  D := connection hm
  u i := functional (y (b i))
  horizontal i := functional_solution hm _ (he (b i))
  independent := by
    apply Connection.independent_over_solution_field (connection hm)
      (C := ℂ) (fun a ha => (hc _).mp ha) _ (fun i => functional_solution hm _ (he (b i)))
    let v : Fin n → K := Pi.single ⟨0,hn⟩ 1
    apply LinearIndependent.of_comp (LinearMap.proj v : ((Fin n → K) → F) →ₗ[ℂ] F)
    convert b.linearIndependent.map' y (LinearMap.ker_eq_bot.mpr hi) using 1 <;> try rfl
    funext i
    exact functional_single (y (b i)) ⟨0,hn⟩
  constants := hc

end
end BinomialPowerSums.SeedGalois
