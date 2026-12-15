import BinomialPowerSums.JetProductDifference

/-!
# Combining independent families of primitives

There is no assumption about independence across the factors. The
derivatives belong to the corresponding factors and an automorphism
on each factor changes the signs of all its integrands.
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

variable [Fintype I] [CharZero S] {J : I → Type} [∀ i, Fintype (J i)]
  {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Algebra S E]
  [IsScalarTower K S E] [IsScalarTower ℂ K E] [Differential E] [DifferentialAlgebra S E]

theorem DifferentialFactors.independent_primitives (d : DifferentialFactors A H)
    (hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c)
    (y : ∀ i, J i → E) (b : ∀ i, J i → S)
    (hy : ∀ i j, (y i j)′ = algebraMap S E (b i j))
    (hb : ∀ i j, b i j ∈ A i)
    (hs : ∀ i, ∃ g ∈ H i, ∀ j, g (b i j) = -b i j)
    (hi : ∀ i, ∀ c : J i → ℂ,
      (∃ w ∈ A i, (∑ j, c j • y i j) = algebraMap S E w) → c = 0) :
    AlgebraicIndependent S (fun p : Σ i, J i => y p.1 p.2) := by
  classical
  let C (c : ℂ) := algebraMap K S (algebraMap ℂ K c)
  have he (c : ℂ) : algebraMap S E (C c) = algebraMap ℂ E c := by
    rw [IsScalarTower.algebraMap_apply ℂ K E,IsScalarTower.algebraMap_apply K S E]
  refine JetPrimitive.independent hc (fun a ha => ?_) (fun p => ⟨_,hy p.1 p.2⟩) ?_
  · obtain ⟨c,rfl⟩ := (hc a).mp ha
    exact ⟨C c,(he c).symm⟩
  rintro c ⟨z,hz⟩
  let x (i : I) := ∑ j, C (c ⟨i,j⟩) * b i j
  have hd (i) :
      (∑ j, c ⟨i,j⟩ • y i j)′ = algebraMap S E (x i) := by
    unfold x
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def,Derivation.leibniz,(hc _).mpr ⟨_,rfl⟩,smul_zero,
      add_zero,smul_eq_mul,hy,map_mul,he]
  have hz' : z′ = ∑ i, x i := by
    apply (algebraMap S E).injective
    rw [← deriv_algebraMap,← hz,Fintype.sum_sigma,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => hd i
  have hm (i) : x i ∈ A i :=
    (A i).sum_mem fun j _ => (A i).mul_mem ((A i).algebraMap_mem _) (hb i j)
  funext p
  obtain ⟨i,k⟩ := p
  obtain ⟨g,hg,hneg⟩ := hs i
  obtain ⟨w,hw,hw'⟩ := d.isolate x hm z hz' i g hg (by
    simp only [x,C,map_sum,map_mul,g.commutes,hneg,mul_neg,Finset.sum_neg_distrib])
  have ht : ((∑ j, c ⟨i,j⟩ • y i j) - algebraMap S E w)′ = 0 := by
    rw [map_sub,hd,deriv_algebraMap,hw',sub_self]
  obtain ⟨a,ha⟩ := (hc _).mp ht
  have h0 : (fun j => c ⟨i,j⟩) = 0 := by
    apply hi
    refine ⟨C a + w,(A i).add_mem ((A i).algebraMap_mem _) hw,?_⟩
    rw [map_add,he,← ha,sub_add_cancel]
  exact congrFun h0 k

end
end BinomialPowerSums.JetProduct
