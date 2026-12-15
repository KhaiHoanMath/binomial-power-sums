import BinomialPowerSums.ComparisonPositiveTaylor
import BinomialPowerSums.ComparisonPositiveFactorial

/-! # One normalized derivative at each prime

Fix an integral Euler matrix. In the Newton expansion of the (j+1)-st
curvature power, terms of order below (j+1)p already have one spare
factor of p by the factorial valuation. It therefore suffices to test
the single order (j+1)p. In the opposite direction this forces the
maximal possible denominator at the same order whenever a lower
curvature bound obstructs divisibility.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b j r n : ℕ} {P : ℕ → ℕ}

variable (B : Module.Basis ι QK V) [Fact p.Prime]
local notation "Lat" => basisLattice B p

/-- The factorial multiple is integral in every order. -/
theorem taylor_factorial_mem (h : ∀ i, euler D (B i) ∈ Lat) {x : V} (hx : x ∈ Lat)
    (n : ℕ) : n.factorial • taylor D x n ∈ Lat := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have he := euler_mem_basisLattice B D h ih
    rw [map_nsmul,euler_taylor,smul_add,smul_comm n.factorial n] at he
    rw [Nat.factorial_succ,Nat.mul_comm,mul_smul]
    simpa only [add_sub_cancel_left] using (Lat).sub_mem he ((Lat).nsmul_mem ih n)

/-- Before the endpoint no additional geometric input is required. -/
theorem taylor_mem_before (h : ∀ i, euler D (B i) ∈ Lat) {x : V} (hx : x ∈ Lat)
    (hj : j < p) (hn : n < (j+1)*p) : p^j • taylor D x n ∈ Lat := by
  have he := smul_mem_basisLattice B (factorial_good hj hn) (taylor_factorial_mem B h hx n)
  have hne : (n.factorial : QK) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rwa [← Nat.cast_smul_eq_nsmul QK,smul_smul,div_mul_cancel₀ _ hne,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul] at he

/-- In particular the denominator at order b p costs at most b powers. -/
theorem taylor_mem_at (h : ∀ i, euler D (B i) ∈ Lat) {x : V} (hx : x ∈ Lat)
    (hb : b < p) : p^b • taylor D x (b*p) ∈ Lat :=
  taylor_mem_before B h hx hb (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
    (Fact.out : p.Prime).pos)

omit [Fintype ι] in
private theorem from_taylor_range {x : V}
    (h : ∀ n ≤ (j+1)*p, p^j • taylor D x n ∈ Lat) :
    (psi D p)^[j+1] x ∈ multiples (Lat) p := by
  obtain ⟨c,hc⟩ := psi_expansion D (Fact.out : p.Prime) (j+1) x
  refine ⟨p^j • ∑ i, c i • taylor D x i.val,?_,?_⟩
  · rw [Finset.smul_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [smul_comm]
    exact (Lat).zsmul_mem (h _ (Nat.le_of_lt_succ i.isLt)) _
  · rw [hc,pow_succ',mul_smul]

/-- Test the divided derivative of order (j+1)p alone on the basis. -/
def TaylorTest (D : Connection QK V) (B : Module.Basis ι QK V) (p j : ℕ) [Fact p.Prime] :
    Prop := ∀ i, p^j • taylor D (B i) ((j+1)*p) ∈ basisLattice B p

theorem TaylorTest.matrix (h : TaylorTest D B p j) (hj : j < p)
    (he : ∀ i, euler D (B i) ∈ Lat) : MatrixBound D B p (j+1) := by
  intro i
  apply from_taylor_range B (D := D) (j := j) (x := B i)
  intro n hn
  rcases hn.eq_or_lt with rfl|hlt
  · exact h i
  · exact taylor_mem_before B he (basis_mem B i) hj hlt

omit [Fact p.Prime] in
theorem curvature_of_taylor
    (h : ∀ n : ℕ, ∃ p ≥ n, ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
                                           TaylorTest D B p j) :
    CurvatureBound D (j+1) := by
  choose P hP hprime ht using h
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  apply matrix_curvature_bound hp B
  have he := eventually_all.mpr fun i => eventually_mem B hp (euler D (B i))
  filter_upwards [hp.tends.eventually (eventually_gt_atTop j),he] with n hj hn
  let : Fact (P n).Prime := ⟨hprime n⟩
  exact (ht n).matrix B hj hn

/-- The exact power of p needed to clear the single matrix in the
chosen basis. -/
def TaylorCost (D : Connection QK V) (B : Module.Basis ι QK V) (p b : ℕ) [Fact p.Prime] :
    Prop := IsLeast {m : ℕ | ∀ i, p^m • taylor D (B i) (b*p) ∈ basisLattice B p} b

omit [Fact p.Prime] in
theorem eventual_cost (h : ¬ CurvatureBound D (j+1)) :
    ∀ᶠ p in (atTop : Filter ℕ), ∀ hp : Nat.Prime p, letI : Fact (Nat.Prime p) := ⟨hp⟩; TaylorCost D B p (j+1) := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose P hP hprime hbad using hh
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  apply h
  apply matrix_curvature_bound hp B
  have he := eventually_all.mpr fun i => eventually_mem B hp (euler D (B i))
  filter_upwards [hp.tends.eventually (eventually_gt_atTop (j+1)),he] with n hj hn
  let : Fact (P n).Prime := ⟨hprime n⟩
  apply TaylorTest.matrix B _ (by omega) hn
  by_contra ht
  apply hbad n
  refine ⟨fun i => taylor_mem_at B hn (basis_mem B i) hj,?_⟩
  intro m hm
  by_contra! hlt
  apply ht
  intro i
  rw [show (P n)^j = (P n)^(j-m) * (P n)^m by
    rw [← pow_add,Nat.sub_add_cancel (show m ≤ j by omega)],mul_smul]
  exact (basisLattice B (P n)).nsmul_mem (hm i) _

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
