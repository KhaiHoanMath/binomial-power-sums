import BinomialPowerSums.GeometricObstructionTransfer

/-! # An actual formal monodromy block for every seed equation

For both signs the block is on the scalar operator quotient itself,
over the original rational function field. The automorphism of the
fixed differential extension ℂ((z))(log z) sends log z to log z + 1.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound DifferentialEquation RelativePeriodAlgebra HarmonicPeriods Polynomial
open SeedFactorialContinuation SeedRestoredTaylorContinuation SeedSharp
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential LogField := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : DifferentialAlgebra QK LogField where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative (coefficient (baseMap a)) =
      coefficient (baseMap (rationalParameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg coefficient (baseMap_derivative a)

local notation "realization" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {m : ℕ}

/-- A polynomial logarithmic solution of exact degree q supplies a
length q+1 block on the actual operator quotient. -/
theorem block_of_polynomial {q : ℕ} {R : Fin (m+1) → QK} (p : L[X])
    (hp : (∑ i, R i • (polynomialConnection.deriv^[i.val]) p) = 0)
    (hd : p.natDegree ≤ q) (hn : p.coeff q ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).HasLongBlock monodromy q := by
  let c := fun i => coefficient (p.coeff i)
  have ht : realization p = ∑ j ∈ Finset.range (q+1), c j * logarithm ^ j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
    rfl
  refine scalarOperatorConnection_long_block monodromy_logarithm c q
    (fun _ _ => monodromy_coefficient _) ((map_ne_zero_iff _ coefficient.injective).mpr hn) ?_
  have hder (j : ℕ) : realization ((polynomialConnection.deriv^[j]) p) =
      (Differential.deriv^[j]) (realization p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact realization_derivative _
  rw [← ht]
  have hv := congrArg realization hp
  simpa only [differentialCoefficients,map_sum,Finsupp.linearCombination_single,
    Algebra.smul_def,map_mul,realization_scalar,hder,map_zero] using hv

/-- Every rational differential equation of the ordinary seed has
a formal local block of length r−1, on its own scalar module. -/
theorem ordinary_long_block {r : ℕ} (hr : 2 ≤ r) {R : Fin (m+1) → QK}
    (hR : RationalOperatorAnnihilates R (SeedSharp.primary r)) :
    (scalarOperatorConnection (differentialCoefficients R)).HasLongBlock monodromy (r-2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨p,hp,hd,hn⟩ := polynomial_of_long_solution (s := s)
    (u := fun n => (ordinary (s+1) n : ℚ)) hR (ordinary_long_solution (by omega))
  exact block_of_polynomial p hp hd hn

/-- The alternating seed has the same block length for the same
formal turn, after descent to the original independent variable. -/
theorem alternating_long_block {r : ℕ} (hr : 2 ≤ r) {R : Fin (m+1) → QK}
    (hR : RationalOperatorAnnihilates R (signedPrimary r)) :
    (scalarOperatorConnection (differentialCoefficients R)).HasLongBlock monodromy (r-2) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨p,hp,hd,hn⟩ := polynomial_of_long_solution (s := s)
    (u := fun n => (alternating (s+1) n : ℚ)) hR (alternating_long_solution (by omega))
  exact block_of_polynomial p hp hd hn

end
end BinomialPowerSums.GeometricObstruction
