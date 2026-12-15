import BinomialPowerSums.SeedGaloisGraph
import BinomialPowerSums.SeedGaloisRows
import BinomialPowerSums.SeedJordanSigned

/-!
# Actual solutions of the seed equations in the logarithm field

A rational differential equation on the original Taylor series propagates
to the whole restored space. In the alternating case coefficients are
evaluated at −x² and the derivation is −(2x)⁻¹ d/dx. The base of the
equation is still ℂ(z).
-/

namespace BinomialPowerSums.SeedGalois

open Polynomial Finset FifthComplex SeedJordan SeedFactorialContinuation
  SeedJetEvaluation SeedScalarProductRankContinuation SeedJetCommon
  SeedPropagation QuarticJet.Frobenius
open scoped Differential RatFunc LaurentSeries PowerSeries nonZeroDivisors
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter logarithmAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3500
set_option backward.isDefEq.respectTransparency.types false

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open SeedScalarTaylorContinuation

private theorem stable_euler (a : K) :
    ∃ b : K, logEuler (algebraMap K E a) = algebraMap K E b := by
  let := logarithmDifferentialAlgebra
  exact ⟨RatFunc.X * a′, by rw [map_mul,x_map,← deriv_algebraMap]; rfl⟩

private theorem coefficient_ne : coefficient QuarticJet.x ≠ 0 :=
  (map_ne_zero_iff _ coefficient.injective).mpr QuarticJet.x_ne

private theorem signed_range (a : K) : ∃ b : K, signedMap a = algebraMap K E b := by
  have hp (P : ℂ[X]) :
      ∃ b : K, signedMap (algebraMap ℂ[X] K P) = algebraMap K E b := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨u,hu⟩ := hP
      obtain ⟨v,hv⟩ := hQ
      exact ⟨u+v,by rw [map_add,map_add,hu,hv,map_add]⟩
    | monomial n a =>
      refine ⟨algebraMap ℂ K a * (-(RatFunc.X : K)^2)^n,?_⟩
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X,
        RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C,map_mul,map_pow,signedMap_X,
        signedMap_constant,map_mul,map_pow,map_neg,map_pow,x_map]
      rw [IsScalarTower.algebraMap_apply ℂ L E]
      change coefficient (algebraMap ℂ L a) * _ =
        coefficient (algebraMap K L (algebraMap ℂ K a)) * _
      rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
      congr 2
      change _ = ((C a : K) : L)
      rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C,LaurentSeries.algebraMap_apply]
  induction a using RatFunc.induction_on with
  | f P Q _ =>
    obtain ⟨p,hp₁⟩ := hp P
    obtain ⟨q,hq⟩ := hp Q
    exact ⟨p/q, by rw [map_div₀,map_div₀]; exact congrArg₂ (· / ·) hp₁ hq⟩

private theorem map_jets (φ : L →+* E) (D : Derivation ℤ E E)
    (hD : ∀ a, D (φ a) = φ (CompanionJets.laurentD a))
    (u : ℕ → ℂ) {m : ℕ} (R : Fin m → K)
    (hR : ∑ i,R i • ComplexSeed.jet u i.val = 0) :
    ∑ i, φ (algebraMap K L (R i)) * D^[i.val] (φ (ComplexSeed.jet u 0)) = 0 := by
  have he (k : ℕ) : D^[k] (φ (ComplexSeed.jet u 0)) = φ (ComplexSeed.jet u k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,hD]
      exact congrArg φ (ComplexSeed.deriv_jet u k)
  simpa only [he,map_sum,Algebra.smul_def,map_mul,map_zero] using congrArg φ hR

theorem ordinary_equation (r : ℕ) (hr : 2 ≤ r) {m : ℕ} (R : Fin m → K)
    (hR : ∑ i,R i • ComplexSeed.jet (ComplexSeed.ordinarySeries r) i.val = 0)
    (f : LogSeries ℂ) (hf : f ∈ restoredProductSpace r) :
    ∑ i, algebraMap K E (R i) *
      QuarticJet.Frobenius.logDerivative^[i.val] (realize f) = 0 := by
  have hc : Bounded (seed r (1:ℂ)) := by
    rw [← SeedPropagation.Descent.ordinary_seed]
    exact bounded_constant _
  apply transfer_scaled logEuler stable_euler QuarticJet.Frobenius.logDerivative
    RatFunc.X⁻¹ (fun x => ?_) (algebraMap K E) (fun a => ⟨a,rfl⟩)
    (realize (seed r 1)) (realize f)
    (fun a k => transfer_euler hc (bounded_ordinary hr hf) (complex_ordinary r hr).1 hf a k) R
  · rw [← SeedPropagation.Descent.ordinary_seed,realize_constant]
    exact map_jets coefficient _ (fun a => FormalLog.derivative_coefficient L _ a)
      _ R hR
  · rw [map_inv₀,x_map,logEuler,Derivation.smul_apply,smul_eq_mul,
      inv_mul_cancel_left₀ coefficient_ne]

theorem alternating_equation (r : ℕ) (hr : 2 ≤ r) {m : ℕ} (R : Fin m → K)
    (hR : ∑ i,R i • ComplexSeed.jet (ComplexSeed.alternatingSeries r) i.val = 0)
    (f : LogSeries ℂ) (hf : f ∈ restoredAlternatingProductSpace r) :
    ∑ i, signedMap (R i) * signedDerivative^[i.val] (realize f) = 0 := by
  have hc : Bounded (seed r (-1:ℂ)) := by
    rw [← SeedPropagation.Descent.signed_seed]
    exact bounded_constant _
  have he (x : E) : signedDerivative x =
      algebraMap K E ((-(2*RatFunc.X))⁻¹ * RatFunc.X⁻¹) * logEuler x := by
    rw [map_mul,map_inv₀,map_neg,map_mul,map_ofNat,x_map,map_inv₀,x_map,
      signedDerivative,logEuler,Derivation.smul_apply,Derivation.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_assoc,inv_mul_cancel_left₀ coefficient_ne]
  refine transfer_scaled logEuler stable_euler signedDerivative _ he signedMap signed_range
    (realize (seed r (-1))) (realize f)
    (fun a k => transfer_euler hc (bounded_alternating hr hf)
      (complex_alternating r hr).1 hf a k) R ?_
  have hs : realize (seed r (-1)) =
      signedLaurent (ComplexSeed.jet (ComplexSeed.alternatingSeries r) 0) := by
    rw [← SeedPropagation.Descent.signed_seed]
    exact (signedLaurent_emb (ComplexSeed.alternatingSeries r)).symm
  rw [hs]
  exact map_jets signedLaurent.toRingHom signedDerivative signedLaurent_derivative _ R hR

end
end BinomialPowerSums.SeedGalois
