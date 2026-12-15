import BinomialPowerSums.KatzReductionPrimes
import BinomialPowerSums.KatzFreeLattice
import BinomialPowerSums.GeometricDegreePrimes

/-!
# Exact nilpotence from the Laurent obstruction

If the exponent j fails the arithmetic test, no integral model can
have vanishing jth curvature power at unboundedly many primes. Thus
a free model satisfying the degree-j upper bound has nilpotence index
exactly j+1 at every sufficiently large prime.
-/

namespace BinomialPowerSums.Katz

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter KatzCoherent KatzOrder
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 450
local notation "K" => RatFunc ℚ

variable {V : Type} [AddCommGroup V] [Module K V]
    {D : Connection K V} {j : ℕ} {s : Finset K}

variable {ι : Type} [Fintype ι] {B : Module.Basis ι K V} (R : Model D B)
    (hr : RestrictedOrder R.generators) {p : ℕ}

/-- A zero curvature power in the quotient gives the corresponding
divisibility for every vector of the lattice. -/
theorem power_divisible (hp : p.Prime) (hz : (R.pCurvature hr hp)^j = 0) :
    ∀ v ∈ R.lattice, (psi D p)^[j] v ∈ multiples R.lattice p := by
  have hn : (-(R.pCurvature hr hp))^j = 0 := by rw [neg_pow,hz,mul_zero]
  apply (R.reduced_nilpotent_iff p j).mp
  intro x
  have he : ⇑(-(R.pCurvature hr hp)) = ⇑(curvature (R.reducedEuler p) p) := by
    funext y
    rw [LinearMap.neg_apply,R.pCurvature_apply,neg_sub]
    rfl
  rw [← he,← Module.End.pow_apply,hn]
  rfl

/-- This lower bound applies to every free model over a restricted
order, including a model unrelated to the geometric construction. -/
theorem eventual_nonzero (hl : ¬ CurvatureBound D j) :
    ∀ᶠ l : ℕ in atTop, ∀ hp : l.Prime, (R.pCurvature hr hp)^j ≠ 0 := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose P hP hp hz using h
  have hpr : Primes P := ⟨hp,tendsto_atTop_mono hP tendsto_id⟩
  apply hl
  apply matrix_curvature_bound hpr B
  filter_upwards [hpr.adjoin R.generators] with i hi
  intro k
  obtain ⟨w,hw,e⟩ := power_divisible R hr (hp i) (hz i) _ (R.basis k)
  exact ⟨w,fun t => hi _ (hw t),e⟩

/-- A basis and order valid at every prime, with the exact nilpotence
index outside a finite set. The endomorphism has sign Tᵖ − T. -/
def ExactIndex (D : Connection K V) (b : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Module.Basis (Fin n) K V) (R : Model D B)
    (hr : RestrictedOrder R.generators),
      (RatFunc.X : K)⁻¹ ∈ orderRing R.generators ∧
      (∀ l : ℕ, ∀ hp : l.Prime, (R.pCurvature hr hp)^b = 0) ∧
      ∀ᶠ l : ℕ in atTop, ∀ hp : l.Prime,
        IsLeast {k : ℕ | (R.pCurvature hr hp)^k = 0} b

theorem Lattice.exactIndex {M : Submodule (orderRing s) V} (h : Lattice D j M)
    (hl : ¬ CurvatureBound D j) : ExactIndex D (j+1) := by
  obtain ⟨_,n,B,R,hr,hu,hd⟩ := h.free
  have hupper (l : ℕ) (hp : l.Prime) := R.pCurvature_pow hr hp (hd l hp)
  refine ⟨n,B,R,hr,hu,hupper,?_⟩
  filter_upwards [eventual_nonzero R hr hl] with l hl' hp
  refine ⟨hupper l hp,?_⟩
  intro b hb
  change (R.pCurvature hr hp)^b = 0 at hb
  by_contra hle
  apply hl' hp
  rw [← Nat.add_sub_of_le (show b ≤ j by omega),pow_add,hb,zero_mul]

end
end BinomialPowerSums.Katz
