import BinomialPowerSums.SeedRamifiedParity
import BinomialPowerSums.SeedRamifiedSharp

/-! # An odd Laurent branch for every signed seed of exponent at least four

The first odd restored primitive survives exactly in the range `r ≥ 4`.
Its value is a log-free solution on the signed double cover. Its
nonzero odd coefficient forces even ramification for every nilpotent
frame on the scalar quotient.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.OddBranch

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
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open SeedJordan
local notation "ρ" => (signedPull.comp baseMap)
variable {e n d b : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V} {F : Frame he n d V}

open Parity PrincipalAnnihilator DifferentialBound HarmonicPeriods
open SeedFactorialContinuation SeedScalarCompatibilityContinuation SeedScalarProductRankContinuation
open SeedOddPrimitiveArithmeticContinuation SeedAlternatingPrimitiveContinuation
open SeedScalarTaylorContinuation SeedLowerImageContinuation TensorChains SeedSharp
open SeedBesselProductContinuation
local notation "E" => QuarticJet.Frobenius.LogField

@[instance_reducible] private def signedAlgebraL : Algebra QK L := (ρ).toAlgebra
local instance signedDifferentialL : Differential L := ⟨(-(2*x))⁻¹ • laurentD⟩
attribute [local instance] signedAlgebraL

private theorem den_ne : -(2 * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) x_ne)

local instance signedDifferentialAlgebraL : DifferentialAlgebra QK L where
  deriv_algebraMap a := by
    change ((-(2*x))⁻¹ • laurentD) (signedPull (baseMap a)) = signedPull (baseMap a′)
    rw [Derivation.smul_apply,smul_eq_mul,signedPull_derivative,baseMap_derivative,
      inv_mul_cancel_left₀ den_ne]

private theorem coefficient_derivative (a : L) :
    coefficient a′ = signedDerivative (coefficient a) := by
  change coefficient (((-(2*x))⁻¹ • laurentD) a) = _
  rw [signedDerivative,Derivation.smul_apply,Derivation.smul_apply,
    smul_eq_mul,smul_eq_mul,map_mul,map_inv₀,map_neg,map_mul,map_ofNat,
    QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
  rfl

private theorem horizontal {g : V →ₗ[QK] L} (hg : D.IsSolution g) :
    Signed D g.toAddMonoidHom where
  scalar a v := by
    change g (a • v) = _
    rw [LinearMap.map_smul,Algebra.smul_def]
    rfl
  euler v := by
    change 2 * g (z • D.deriv v) = x * laurentD (g v)
    rw [LinearMap.map_smul,Algebra.smul_def,← hg]
    change 2 * (ρ z * (((-(2*x))⁻¹ • laurentD) (g v))) = _
    rw [signed_parameter,Derivation.smul_apply,smul_eq_mul,← mul_assoc (2 : L),
      show (2 : L) * (-x ^ 2) = x * (-(2 * x)) by ring,
      mul_assoc,mul_inv_cancel_left₀ den_ne]

private theorem signed_solution {R : Fin (n+1) → QK} (a : L)
    (ha : ∑ j, signedMap (ofRational (R j)) *
      signedDerivative^[j.val] (coefficient a) = 0) :
    ∃ f, Signed (scalarOperatorConnection (differentialCoefficients R)) f ∧
      f (generator (differentialCoefficients R)) = a := by
  have hd (j : ℕ) : coefficient ((Differential.deriv^[j]) a) =
      signedDerivative^[j] (coefficient a) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      coefficient_derivative,ih]
  have hp : Finsupp.linearCombination QK (fun j => (Differential.deriv^[j]) a)
      (differentialCoefficients R) = 0 := by
    apply coefficient.injective
    simp only [differentialCoefficients,map_sum,Finsupp.linearCombination_single,
      Algebra.smul_def,map_mul,hd,map_zero]
    exact ha
  obtain ⟨g,hg,heq⟩ := solution_on_scalarOperatorConnection hp
  exact ⟨_,horizontal hg,heq⟩

variable {r : ℕ}

private def oddRow (r m : ℕ) : ℂ := - (oddSignedCompanion r 0 m : ℂ)

private theorem oddRow_nonzero (hr : 4 ≤ r) : ∃ m, Odd m ∧ oddRow r m ≠ 0 := by
  by_contra! hz
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply (oddSignedCompanion_linearIndependent s 1).ne_zero (0 : Fin 1)
  change ((fun m => (oddSignedCompanion (s+1) 0 m : ℂ)) :
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ) = 0
  have h : (fun m => (oddSignedCompanion (s+1) 0 m : ℂ)) = (fun _ => 0) := by
    funext m
    rcases Nat.even_or_odd m with hm|hm
    · obtain ⟨k,hk⟩ := hm
      rw [hk,← two_mul,oddSignedCompanion_even_row,Rat.cast_zero]
    · exact neg_eq_zero.mp (hz m hm)
  rw [h]
  rfl

private theorem oddRow_mem (hr : 4 ≤ r) :
    constantSeries (oddRow r) ∈ restoredAlternatingProductSpace r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let j : AlternatingBottom (s+1) := ⟨⟨1,by omega⟩,by
    unfold remainingHeights len
    dsimp
    omega⟩
  refine ((alternating_log_free_iff s _).mpr ?_).1
  apply Submodule.subset_span
  refine ⟨j,?_⟩
  funext m
  change restore (s+1) (primitive (s+1) (-1 : ℂ) 1) m = Polynomial.C (oddRow (s+1) m)
  have h := restore_primitive_eq_row (K := ℂ) (s+1) (-1) 1 m
  rw [Int.cast_neg,Int.cast_one,pow_one,neg_one_mul,Rat.cast_neg] at h
  exact h

theorem even_required (hr : 4 ≤ r) {R : Fin (n+1) → QK}
    (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (h : HasFrameAt he (scalarOperatorConnection (differentialCoefficients R)) b) :
    Even e := by
  obtain ⟨m,hm,hn⟩ := oddRow_nonzero hr
  have hs := SeedGalois.alternating_equation r (by omega) (fun i => ofRational (R i))
    (rational_to_complex (a := fun k => (alternating r k : ℚ))
      (fun k => by simp [ComplexSeed.alternatingSeries]) hR) _ (oddRow_mem hr)
  rw [realize_constant] at hs
  obtain ⟨f,hf,hg⟩ := signed_solution (R := R) (emb (PowerSeries.mk (oddRow r))) hs
  apply hf.even_of_odd_coeff h (v := generator (differentialCoefficients R))
    (m := (m : ℤ)) (by exact_mod_cast hm)
  rw [hg]
  change (PowerSeries.mk (oddRow r) : L).coeff m ≠ 0
  simpa only [PowerSeries.coeff_coe,not_lt.mpr (Int.natCast_nonneg m),if_false,
    Int.natAbs_natCast,PowerSeries.coeff_mk] using hn

end
end BinomialPowerSums.GeometricObstruction.Ramified.OddBranch
