import BinomialPowerSums.SeedRamifiedPoles
import BinomialPowerSums.SeedRamifiedField

/-! # Rational horizontal solutions are polynomial in the logarithm

Every collection of horizontal solutions is spanned over the constants
by finitely many of them. At any given vector their values consequently
have a common denominator. Stability under inverse translation excludes
all poles in the formal logarithm. No full solution hypothesis is needed.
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

include h in
theorem common_denominator (D : Connection QK V) (v : V) :
    ∃ p : L[X], p ≠ 0 ∧ ∀ f : V →ₗ[QK] E, D.IsSolution f →
      ∃ q : L[X], inc p * f v = inc q := by
  classical
  let A := {f : V →ₗ[QK] E | D.IsSolution f}
  let u : A → V →ₗ[QK] E := fun g => g.val
  obtain ⟨ι,j,_,hsp,hi⟩ := exists_linearIndependent' E u
  have : Finite ι := hi.finite
  let := Fintype.ofFinite ι
  let g := u ∘ j
  have hg : ∀ i, D.IsSolution (g i) := fun i => (j i).prop
  let p := ∏ i, RatFunc.denom (g i v)
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => RatFunc.denom_ne_zero _)
  have clear (i : ι) : ∃ q : L[X], inc p * g i v = inc q := by
    have hdiv : RatFunc.denom (g i v) ∣ p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨q,hq⟩ := (RatFunc.denom_dvd hp).mp hdiv
    exact ⟨q,by rw [hq,mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hp)]⟩
  choose q hq using clear
  refine ⟨p,hp,fun f hf => ?_⟩
  have hm : f ∈ Submodule.span E (Set.range g) := by
    rw [show Set.range g = Set.range (u ∘ j) from rfl,hsp,show Set.range u = A from Subtype.range_val]
    exact Submodule.subset_span hf
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hm
  have hc := Connection.constants_of_solution_sum Finset.univ a g hg hi (by rw [ha]; exact hf)
  have hv (i) : ∃ c : L, a i = coefficient c := by
    obtain ⟨c,heq⟩ := h.constants _ (hc i (Finset.mem_univ i))
    rw [heq,IsScalarTower.algebraMap_apply ℂ L E]
    exact ⟨_,rfl⟩
  choose c hce using hv
  refine ⟨∑ i, C (c i) * q i,?_⟩
  rw [← ha,LinearMap.sum_apply,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,smul_eq_mul,hce,mul_left_comm,hq,map_mul,RatFunc.algebraMap_C]
  rfl

include h hfix ht hd in
theorem solution_polynomial (f : V →ₗ[QK] E) (hf : D.IsSolution f) (v : V) :
    ∃ p : L[X], f v = inc p := by
  obtain ⟨p,hp,hcommon⟩ := common_denominator h D v
  apply polynomial_of_denominator (σ := σ) (F := L) hfix ht hp
  intro k
  have hk (k : ℕ) (y : E) : ((σ ^ k) y)′ = (σ ^ k) y′ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',AlgEquiv.mul_apply,hd,ih,AlgEquiv.mul_apply]
  apply hcommon ((σ ^ k).symm.toLinearMap.comp f)
  intro x
  change ((σ ^ k).symm (f x))′ = (σ ^ k).symm (f (D.deriv x))
  apply (σ ^ k).injective
  rw [← hk,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,hf]

end
end BinomialPowerSums.GeometricObstruction.Ramified.Formal
