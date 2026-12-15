import BinomialPowerSums.KatzReduction

/-!
# Nontriviality of the reductions outside finitely many primes

For every finitely generated coefficient order in ℚ(z), only finitely
many rational primes can become units. Otherwise the constant Laurent
coefficient of 1 would be small along an unbounded sequence of primes.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open PeriodSubquotient RelativePeriodAlgebra Filter
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ

/-- A finite type order of rational functions only inverts finitely many primes. -/
theorem nonunit_eventually (s : Finset K) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ¬ ((p : orderRing s) ∣ 1) := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose P hP hprime hunit using h
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  have hdiv (i : ℕ) : ∃ a ∈ orderRing s, (1:K) = P i • a := by
    obtain ⟨a,ha⟩ := hunit i
    refine ⟨a.val,a.prop,?_⟩
    rw [← nsmul_eq_mul] at ha
    exact congrArg (fun x : orderRing s => x.val) ha
  have hx := small_of_adjoin hp s (a:=fun _ => 1) (Eventually.of_forall hdiv) 0
  exact one_ne_zero (hx.eq_zero hp (c:=1) (Eventually.of_forall fun _ => by simp))

variable {V : Type} [AddCommGroup V] [Module K V] {ι : Type} {D : Connection K V}
  {B : Module.Basis ι K V} (R : Model D B)

theorem Model.residue_eventually :
    ∀ᶠ p : ℕ in atTop, p.Prime → Nontrivial (R.ResidueRing p) := by
  filter_upwards [nonunit_eventually R.generators] with p hp hprime
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro h
  apply hp hprime
  apply Ideal.mem_span_singleton.mp
  change (1 : orderRing R.generators) ∈ R.reductionIdeal p
  rw [h]
  trivial

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
