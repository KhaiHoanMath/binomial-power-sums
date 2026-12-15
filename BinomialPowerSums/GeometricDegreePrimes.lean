import BinomialPowerSums.GeometricDegreeMatrix
import BinomialPowerSums.GeometricDegreeComparison

/-! # Nonvanishing of curvature powers at every sufficiently large prime

In any fixed rational basis of an ambient connection containing a seed,
the (r−2)nd power of Euler p-curvature has a matrix entry with a p-adic
unit Laurent coefficient, at every sufficiently large prime. The entry
and its Laurent exponent may depend on p.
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

open DifferentialBound SeedSharp
variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b r n : ℕ} {P : ℕ → ℕ}

theorem matrix_curvature_bound (hp : Primes P) (B : Module.Basis ι QK V)
    (h : ∀ᶠ i in atTop, letI : Fact (P i).Prime := ⟨hp.prime i⟩
                        MatrixBound D B (P i) b) :
    CurvatureBound D b := by
  refine ⟨P,hp,?_⟩
  intro v f m φ
  have ht := eventually_all.mpr (fun j => eventually_mem B hp (euler D (B j)))
  have hf := eventually_all.mpr (fun j => hp.rational (f (B j)))
  filter_upwards [h,ht,hf,eventually_mem B hp v,hp.integral (φ 1)] with i hi hT hF hv hφ
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  obtain ⟨z,hz,he⟩ := MatrixBound.apply hi hT hv
  change (psi D (P i))^[b] v = P i • z at he
  obtain ⟨q,hq,hint⟩ := test_mem_basisLattice B f hF hz m
  have heq : (q : ℂ) = q • (1 : ℂ) := by simp
  rw [he,map_nsmul,map_nsmul,HahnSeries.coeff_smul,hq,heq,map_nsmul,map_smul,smul_eq_mul,
    nsmul_eq_mul,padicNorm.mul,padicNorm.mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (padicNorm.nonneg _)
    padicNorm.padicNorm_p_lt_one_of_prime (mul_le_one₀ hint (padicNorm.nonneg _) hφ)

/-- Witness a nonzero coefficient of the reduced matrix. -/
def UnitEntry (D : Connection QK V) (B : Module.Basis ι QK V) (p b : ℕ) : Prop :=
  ∃ (i j : ι) (m : ℤ) (q : ℚ),
    (baseMap (B.repr ((psi D p)^[b] (B i)) j)).coeff m = (q : ℂ) ∧ padicNorm p q = 1

variable [Fact p.Prime]

private theorem norm_div_le {q : ℚ} (h : padicNorm p q < 1) : padicNorm p (q / p) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  have hp : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := padicNorm.values_discrete hq
  have hn : -k < 0 := by
    rw [hk,← zpow_zero (p : ℚ),zpow_lt_zpow_iff_right₀ hp] at h
    exact h
  rw [padicNorm.div,padicNorm.padicNorm_p_of_prime,hk,div_le_iff₀ (by positivity),one_mul,
    ← zpow_neg_one]
  exact zpow_le_zpow_right₀ hp.le (by omega)

private theorem matrixBound_of_no_unit {B : Module.Basis ι QK V}
    (hT : ∀ i, euler D (B i) ∈ basisLattice B p)
    (h : ¬ UnitEntry D B p b) : MatrixBound D B p b := by
  have hp : (p : QK) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro i
  let v := (curvature (euler D) p)^[b] (B i)
  have hv : v ∈ basisLattice B p := by
    unfold v
    clear h
    induction b with
    | zero => exact basis_mem B i
    | succ b ih => rw [Function.iterate_succ_apply']; exact curvature_mem hT ih
  refine ⟨(p : QK)⁻¹ • v,?_,?_⟩
  · intro j m
    have hmap : ((p : L))⁻¹ = algebraMap ℂ L (p : ℂ)⁻¹ := by rw [map_inv₀,map_natCast]
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_natCast,hmap,
      constant_mul_coeff]
    obtain ⟨q,hq,hle⟩ := hv j m
    have hlt : padicNorm p q < 1 :=
      hle.lt_of_ne fun he => h ⟨i,j,m,q,hq,he⟩
    exact ⟨q/p,by rw [hq,Rat.cast_div,Rat.cast_natCast,div_eq_inv_mul],norm_div_le hlt⟩
  · rw [← Nat.cast_smul_eq_nsmul QK,smul_inv_smul₀ hp]

/-- Failure of the weak divisibility test forces a unit coefficient at
*every* sufficiently large prime, in any one fixed basis. -/
theorem eventually_unit_entry (B : Module.Basis ι QK V) (h : ¬ CurvatureBound D b) :
    ∀ᶠ p in atTop, p.Prime → UnitEntry D B p b := by
  by_contra ht
  rw [eventually_atTop] at ht
  push Not at ht
  choose P hP hprime hbad using ht
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  apply h
  apply matrix_curvature_bound hp B
  filter_upwards [eventually_all.mpr (fun j => eventually_mem B hp (euler D (B j)))] with i hi
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  exact matrixBound_of_no_unit hi (hbad i)

theorem ordinary_unit_entry (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D)
    (B : Module.Basis ι QK V) (hb : b < r-1) :
    ∀ᶠ p in atTop, p.Prime → UnitEntry D B p b :=
  eventually_unit_entry B fun h => hb.not_ge (ordinary_curvature_lower hr hμ hR hl h hsub)

theorem alternating_unit_entry (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D)
    (B : Module.Basis ι QK V) (hb : b < r-1) :
    ∀ᶠ p in atTop, p.Prime → UnitEntry D B p b :=
  eventually_unit_entry B fun h => hb.not_ge (alternating_curvature_lower hr hμ hR hl h hsub)

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
