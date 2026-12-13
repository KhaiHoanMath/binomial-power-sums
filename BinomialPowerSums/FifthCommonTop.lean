import BinomialPowerSums.FifthFullSolutions

/-!
# A common top variation in the actual fifth-power solution system

Every nonzero horizontal functional has a nonzero constant multiple of
the last member of the logarithmic variation basis as a top variation.
The full solution system and its constant field have already been proved.
-/

namespace BinomialPowerSums.FifthFrobenius.Full

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "E" => QuarticJet.Frobenius.LogField
local notation "σ" => QuarticJet.Frobenius.monodromy

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

theorem variation_next (i : Fin 3) :
    variationFunctional (basisFunctionals i.castSucc) = basisFunctionals i.succ := by
  apply solution_ext (variationFunctional_isSolution (basisFunctionals_solution i.castSucc))
    (basisFunctionals_solution i.succ)
  rw [variationFunctional_apply,basisFunctionals_value,basisFunctionals_value]
  simp only [Fin.val_castSucc,Fin.val_succ,Function.iterate_succ_apply']

theorem variation_last : variationFunctional (basisFunctionals 3) = 0 := by
  apply solution_ext (variationFunctional_isSolution (basisFunctionals_solution 3))
    (by intro x; simp)
  rw [variationFunctional_apply,basisFunctionals_value]
  exact fourth_variation

private theorem variation_add (u v : E) :
    variation σ (u+v) = variation σ u + variation σ v := by
  simp only [variation,map_add]
  ring

private theorem variation_complex_mul (c : ℂ) (u : E) :
    variation σ (algebraMap ℂ E c*u) = algebraMap ℂ E c*variation σ u := by
  have hc : σ (algebraMap ℂ E c) = algebraMap ℂ E c :=
    ((FormalLog.turn L).restrictScalars ℂ).commutes c
  simp only [variation,map_mul,hc,mul_sub]

/-- Every nonzero solution functional reaches a nonzero multiple of
the last variation, after at most three applications of `σ−1`. -/
theorem common_top (f : Module →ₗ[K] E) (hf : connection.IsSolution f) (hne : f ≠ 0) :
    ∃ (n : ℕ) (c : E), n ≤ 3 ∧ c ≠ 0 ∧
      ∀ x, (variation σ)^[n] (f x) = c*basisFunctionals 3 x := by
  obtain ⟨a,ha⟩ := constant_expansion f hf
  have h0 (x) : f x = algebraMap ℂ E (a 0)*basisFunctionals 0 x +
      algebraMap ℂ E (a 1)*basisFunctionals 1 x +
      algebraMap ℂ E (a 2)*basisFunctionals 2 x +
      algebraMap ℂ E (a 3)*basisFunctionals 3 x := by
    simpa [Fin.sum_univ_succ,add_assoc] using ha x
  have hb0 (x) : variation σ (basisFunctionals 0 x) = basisFunctionals 1 x :=
    DFunLike.congr_fun (variation_next (0 : Fin 3)) x
  have hb1 (x) : variation σ (basisFunctionals 1 x) = basisFunctionals 2 x :=
    DFunLike.congr_fun (variation_next (1 : Fin 3)) x
  have hb2 (x) : variation σ (basisFunctionals 2 x) = basisFunctionals 3 x :=
    DFunLike.congr_fun (variation_next (2 : Fin 3)) x
  have hb3 (x) : variation σ (basisFunctionals 3 x) = 0 :=
    DFunLike.congr_fun variation_last x
  have h1 (x) : variation σ (f x) =
      algebraMap ℂ E (a 0)*basisFunctionals 1 x +
      algebraMap ℂ E (a 1)*basisFunctionals 2 x +
      algebraMap ℂ E (a 2)*basisFunctionals 3 x := by
    rw [h0]
    simp only [variation_add,variation_complex_mul,hb0,hb1,hb2,hb3,mul_zero,add_zero]
  have h2 (x) : (variation σ)^[2] (f x) =
      algebraMap ℂ E (a 0)*basisFunctionals 2 x +
      algebraMap ℂ E (a 1)*basisFunctionals 3 x := by
    rw [Function.iterate_succ_apply',Function.iterate_one,h1]
    simp only [variation_add,variation_complex_mul,hb1,hb2,hb3,mul_zero,add_zero]
  have h3 (x) : (variation σ)^[3] (f x) =
      algebraMap ℂ E (a 0)*basisFunctionals 3 x := by
    rw [Function.iterate_succ_apply',h2]
    simp only [variation_add,variation_complex_mul,hb2,hb3,mul_zero,add_zero]
  by_cases ha0 : a 0 = 0
  · by_cases ha1 : a 1 = 0
    · by_cases ha2 : a 2 = 0
      · have ha3 : a 3 ≠ 0 := by
          intro ha3
          apply hne
          ext x
          simp [h0,ha0,ha1,ha2,ha3]
        refine ⟨0,algebraMap ℂ E (a 3),by decide,
          (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha3,?_⟩
        intro x
        simpa only [Function.iterate_zero_apply,ha0,ha1,ha2,map_zero,zero_mul,zero_add] using h0 x
      · refine ⟨1,algebraMap ℂ E (a 2),by decide,
          (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha2,?_⟩
        intro x
        simpa only [Function.iterate_one,ha0,ha1,map_zero,zero_mul,zero_add] using h1 x
    · refine ⟨2,algebraMap ℂ E (a 1),by decide,
        (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha1,?_⟩
      intro x
      simpa only [ha0,map_zero,zero_mul,zero_add] using h2 x
  · exact ⟨3,algebraMap ℂ E (a 0),le_rfl,
      (map_ne_zero_iff _ (algebraMap ℂ E).injective).mpr ha0,h3⟩

end
end BinomialPowerSums.FifthFrobenius.Full
