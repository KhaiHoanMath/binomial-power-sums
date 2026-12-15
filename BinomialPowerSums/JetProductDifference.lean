import BinomialPowerSums.JetProductFactors
import BinomialPowerSums.JetPrimitiveRelation

/-!
# A descent argument using one sign change per factor

Suppose a sum of integrands, one in each field, has a primitive in
the compositum. A supported sign change isolates twice one summand.
A second finite difference is constant and changes sign under the
first action. It is therefore zero. Thus the isolated integrand has
a primitive in its own field.
-/

namespace BinomialPowerSums.JetProduct

noncomputable section
open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped RatFunc Differential LaurentSeries
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 6000

variable {I S : Type} [Field S] [Algebra K S] [Differential S]
  {A : I → IntermediateField K S} {H : I → Set (S ≃ₐ[K] S)}

structure DifferentialFactors (A : I → IntermediateField K S)
    (H : I → Set (S ≃ₐ[K] S)) : Prop extends Separated A H where
  generates : join A univ = ⊤
  differential : ∀ i, ∀ g ∈ H i, ∀ z : S, (g z)′ = g z′
  constants : ∀ z : S, z′ = 0 → ∃ a : K, z = algebraMap K S a

namespace DifferentialFactors

variable (d : DifferentialFactors A H)
include d

theorem constant_fixed {x : S} (hx : x′ = 0) (g : S ≃ₐ[K] S) : g x = x := by
  obtain ⟨a,rfl⟩ := d.constants x hx
  exact g.commutes a

theorem second_difference [CharZero S] {i j : I} (hij : i ≠ j)
    {g τ : S ≃ₐ[K] S} (hg : g ∈ H i) (hτ : τ ∈ H j)
    {u : S} (hu : u′ ∈ A i) (hgu : g u′ = -u′) : τ u = u := by
  have ht : (τ u - u)′ = 0 := by
    rw [map_sub,d.differential j τ hτ,d.support j i hij.symm τ hτ _ hu,sub_self]
  have hs : (g u + u)′ = 0 := by
    rw [map_add,d.differential i g hg,hgu,neg_add_cancel]
  have h1 := d.constant_fixed ht g
  have h2 := d.constant_fixed hs τ
  rw [map_sub,d.commute hij hg hτ u (by rw [d.generates]; trivial)] at h1
  rw [map_add] at h2
  linear_combination (h2 - h1) / 2

theorem isolate [Fintype I] [CharZero S] (x : I → S) (hx : ∀ i, x i ∈ A i)
    (z : S) (hz : z′ = ∑ j, x j) (i : I) (g : S ≃ₐ[K] S) (hg : g ∈ H i)
    (hgi : g (x i) = -x i) : ∃ w ∈ A i, w′ = x i := by
  classical
  let u := z - g z
  have hu : u′ = x i + x i := by
    unfold u
    rw [map_sub,d.differential i g hg,hz,map_sum,← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i),hgi,sub_neg_eq_add]
    intro j _ hj
    exact sub_eq_zero.mpr (d.support i j hj.symm g hg _ (hx j)).symm
  have hm : u ∈ A i := by
    apply d.only i u (by rw [d.generates]; trivial)
    intro j hj τ hτ
    exact d.second_difference hj.symm hg hτ (by rw [hu]; exact (A i).add_mem (hx i) (hx i))
      (by rw [hu,map_add,hgi,neg_add])
  refine ⟨u/2,(A i).div_mem hm (by norm_num),?_⟩
  rw [Derivation.leibniz_div,hu]
  simp only [show (2:S)′ = 0 by rw [show (2:S) = 1+1 by norm_num,map_add]; simp,smul_eq_mul,mul_zero,sub_zero]
  field_simp
  ring

end DifferentialFactors
end
end BinomialPowerSums.JetProduct
