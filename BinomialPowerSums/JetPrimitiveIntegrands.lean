import BinomialPowerSums.JetPrimitiveSpan
import BinomialPowerSums.JetPrimitiveRelation

/-!
# Exact primitive relations in homogeneous coordinates

The integrands are the coordinates of a rational right-hand side
in the homogeneous solution basis. Their conjugates transform by
the inverse homogeneous action. If some nonzero constant combination
has a primitive in the homogeneous field, the entire coordinate list
of one nonzero combination of right-hand sides has such primitives.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 9000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}
local notation "V" => Fin n → ℂ
local notation "W" => Fin n → K
local notation "A" => B.Extension


namespace Frame

def expansion (F : Frame n E) (a : Fin n → E) (v : W) := ∑ i, a i * F.u i v

omit [IsScalarTower ℂ K E] [DifferentialAlgebra K E] in
theorem expansion_injective (F : Frame n E) : Function.Injective F.expansion := by
  intro x y hxy
  apply F.independent.fintypeLinearCombination_injective
  apply LinearMap.ext
  intro v
  simpa only [Fintype.linearCombination_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,expansion] using congrFun hxy v

omit [IsScalarTower ℂ K E] [DifferentialAlgebra K E] in
theorem expansion_exists (F : Frame n E) (f : (Fin n → K) →ₗ[K] E) :
    ∃ a : Fin n → E, ∀ v, F.expansion a v = f v := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
    (show f ∈ Submodule.span E (Set.range F.u) by rw [F.span]; trivial)
  refine ⟨a,fun v => ?_⟩
  rw [← ha]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,expansion]

omit [IsScalarTower ℂ K E] [DifferentialAlgebra K E] in
theorem expansion_derivative (F : Frame n E) (a : Fin n → E) (v : W) :
    (F.expansion a v)′ - F.expansion a (F.D.deriv v) =
      F.expansion (fun i => (a i)′) v := by
  simp only [expansion,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz,F.horizontal]
  simp only [smul_eq_mul]
  ring

omit [DifferentialAlgebra K E] in
theorem expansion_action (F : Frame n E) (a : Fin n → E) (σ : automorphisms E)
    (hrat : ∀ v, ∃ k : K, F.expansion a v = algebraMap K E k) :
    ∀ i, (σ⁻¹).val (a i) = ∑ j, algebraMap ℂ E (F.actionMatrix σ i j) * a j := by
  have h : a = (fun i => ∑ j, algebraMap ℂ E (F.actionMatrix σ i j) * σ.val (a j)) := by
    apply F.expansion_injective
    funext v
    obtain ⟨k,hk⟩ := hrat v
    have hs : σ.val (F.expansion a v) = F.expansion a v := by rw [hk,σ.val.commutes]
    rw [← hs]
    simp only [expansion,map_sum,map_mul,F.action_formula,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro i
  have he := congrArg (σ⁻¹).val (congrFun h i)
  simpa only [map_sum,map_mul,Frame.automorphism_constant,
    show ∀ x : E, (σ⁻¹).val (σ.val x) = x from σ.val.symm_apply_apply] using he

end Frame

variable {I : Type} [Fintype I]

private theorem exact_projection (hg : GaloisProperties B h χ) (hv : RankOneVariation B.image)
    (b : I → Fin n → A) (hrat : ∀ j v, ∃ k : K, B.closed.expansion (b j) v = algebraMap K A k)
    (c : I × Fin n → ℂ) (z : A)
    (hz : z′ = ∑ p, algebraMap ℂ A (c p) * b p.1 p.2)
    (D : Matrix (Fin n) (Fin n) ℂ) :
    ∃ w : A, w′ = ∑ j, ∑ i, algebraMap ℂ A (c (j,i)) *
      ∑ k, algebraMap ℂ A (D i k) * b j k := by
  have hmem : D ∈ Submodule.span ℂ (Set.range B.closed.actionMatrix) := by
    rw [hg.action_span hv]
    trivial
  induction hmem using Submodule.span_induction with
  | mem D hD =>
    obtain ⟨σ,rfl⟩ := hD
    refine ⟨(σ⁻¹).val z,?_⟩
    rw [(σ⁻¹).property,hz,Fintype.sum_prod_type]
    simp only [map_sum,map_mul,Frame.automorphism_constant,
      fun j => B.closed.expansion_action (b j) σ (hrat j)]
  | zero => exact ⟨0,by simp⟩
  | add X Y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by simp only [map_add,hu,hv,Matrix.add_apply,add_mul,Finset.sum_add_distrib,mul_add]⟩
  | smul t X _ hx =>
    obtain ⟨u,hu⟩ := hx
    have ht : (algebraMap ℂ A t)′ = 0 := (B.closed.constants _).mpr ⟨t,rfl⟩
    refine ⟨algebraMap ℂ A t * u,?_⟩
    rw [Derivation.leibniz,ht,smul_zero,add_zero,smul_eq_mul,hu]
    simp only [Matrix.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem GaloisProperties.exact_columns (hg : GaloisProperties B h χ)
    (hv : RankOneVariation B.image)
    (b : I → Fin n → A) (hrat : ∀ j v, ∃ k : K, B.closed.expansion (b j) v = algebraMap K A k)
    (c : I × Fin n → ℂ) (z : A)
    (hz : z′ = ∑ p, algebraMap ℂ A (c p) * b p.1 p.2)
    (i : Fin n) : ∃ w : Fin n → A, ∀ k, (w k)′ = ∑ j, algebraMap ℂ A (c (j,i)) * b j k := by
  have hex (k : Fin n) : ∃ w : A, w′ = ∑ j, algebraMap ℂ A (c (j,i)) * b j k := by
    obtain ⟨w,hw⟩ := exact_projection hg hv b hrat c z hz (Matrix.single i k 1)
    refine ⟨w,?_⟩
    simpa [Matrix.single_apply,ite_and,apply_ite] using hw
  exact Classical.skolem.mp hex

end
end BinomialPowerSums.SeedGalois
