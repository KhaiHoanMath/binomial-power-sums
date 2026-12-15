import BinomialPowerSums.ComplexSeedSimple
import BinomialPowerSums.PrimeJetDixonJets

/-!
# Self-adjoint cubic equations on the complex derivative modules

In the independent variable z the ordinary cubic multiplier is
z(1+z)(1−8z) and the alternating one is z(1−27z). Both identities
are expressed using the actual parameter derivation on ℂ(z).
-/

namespace BinomialPowerSums.SeedMixture

open FifthComplex CompanionJets
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private theorem jet_step (u : ℕ → ℂ) (i : ℕ) :
    laurentD (ComplexSeed.jet u i) = ComplexSeed.jet u (i+1) :=
  ComplexSeed.deriv_jet u i

private theorem self_adjoint (u : ℕ → ℂ) (a b : K)
    (h : laurentD ((a : L) * laurentD (ComplexSeed.jet u 0)) =
      (b : L) * ComplexSeed.jet u 0) :
    a • ComplexSeed.jet u 2 + (a′) • ComplexSeed.jet u 1 = b • ComplexSeed.jet u 0 := by
  rw [Derivation.leibniz,FifthComplex.parameter_laurent,jet_step,jet_step] at h
  simp only [Algebra.smul_def,smul_eq_mul] at h ⊢
  linear_combination h

private abbrev z : K := ((Polynomial.X : Polynomial ℂ) : K)

private theorem z_map : algebraMap K L z = PrimeJet.emb PowerSeries.X := by
  rw [z,← RatFunc.coe_coe,Polynomial.coe_X]
  rfl

theorem ordinary_self_adjoint : ∃ a b : K, a ≠ 0 ∧
    a • ComplexSeed.jet (ComplexSeed.ordinarySeries 3) 2 +
      (a′) • ComplexSeed.jet (ComplexSeed.ordinarySeries 3) 1 =
      b • ComplexSeed.jet (ComplexSeed.ordinarySeries 3) 0 := by
  refine ⟨z * ((1+z) * (1-8*z)),2+8*z,?_,self_adjoint _ _ _ PrimeJet.cubic_self_adjoint⟩
  apply (map_ne_zero_iff _ (algebraMap K L).injective).mp
  have he : algebraMap K L (z * ((1+z) * (1-8*z))) =
      PrimeJet.emb (PowerSeries.X * PrimeJet.parameter) := by
    simp only [PrimeJet.parameter,map_mul,map_add,map_sub,map_one,map_ofNat,z_map]
  rw [he]
  apply (map_ne_zero_iff _ PrimeJet.emb_injective).mpr
  apply mul_ne_zero PowerSeries.X_ne_zero
  intro h
  have hh := congrArg PowerSeries.constantCoeff h
  simp [PrimeJet.parameter] at hh

theorem alternating_self_adjoint : ∃ a b : K, a ≠ 0 ∧
    a • ComplexSeed.jet (ComplexSeed.alternatingSeries 3) 2 +
      (a′) • ComplexSeed.jet (ComplexSeed.alternatingSeries 3) 1 =
      b • ComplexSeed.jet (ComplexSeed.alternatingSeries 3) 0 := by
  refine ⟨z * (1-27*z),6,?_,self_adjoint _ _ _ ?_⟩
  · apply (map_ne_zero_iff _ (algebraMap K L).injective).mp
    have he : algebraMap K L (z * (1-27*z)) =
        PrimeJet.emb (PowerSeries.X * PrimeJet.Dixon.parameter) := by
      simp only [PrimeJet.Dixon.parameter,map_mul,map_sub,map_one,map_ofNat,z_map]
    rw [he]
    apply (map_ne_zero_iff _ PrimeJet.emb_injective).mpr
    apply mul_ne_zero PowerSeries.X_ne_zero
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    simp [PrimeJet.Dixon.parameter] at hh
  · rw [map_ofNat]
    exact PrimeJet.Dixon.cubic_self_adjoint

end
end BinomialPowerSums.SeedMixture
