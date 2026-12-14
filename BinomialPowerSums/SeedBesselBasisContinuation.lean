module

public import BinomialPowerSums.SeedBesselContinuation
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Canonical logarithmic Bessel bases in every exponent

The inverse factorial-restoration map gives a linear lift of every
initial polynomial. Restricted to polynomials of degree less than `r`,
this identifies the complete formal solution space of the Bessel
equation with its initial values. Divided powers give the normalized
local basis, on which differentiation in the logarithm lowers the index.
-/

@[expose] public section

namespace BinomialPowerSums.SeedBesselBasisContinuation

open Polynomial SeedFactorialContinuation SeedBesselContinuation
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The inverse factorial transform of the geometric sequence of an
arbitrary initial logarithmic polynomial. -/
def lift (r : ℕ) (ε : K) (p : K[X]) : LogSeries K :=
  Classical.choose ((restore_bijective (K := K) r).surjective (fun n => ε ^ n • p))

theorem restore_lift (r : ℕ) (ε : K) (p : K[X]) (n : ℕ) :
    restore r (lift r ε p) n = ε ^ n • p :=
  congrFun (Classical.choose_spec
    ((restore_bijective (K := K) r).surjective (fun n => ε ^ n • p))) n

@[simp] theorem lift_initial (r : ℕ) (ε : K) (p : K[X]) :
    lift r ε p 0 = p := by
  simpa only [restore_zero, pow_zero, one_smul] using restore_lift r ε p 0

/-- The lifting map is linear on all initial log polynomials. -/
def liftLinear (r : ℕ) (ε : K) : K[X] →ₗ[K] LogSeries K where
  toFun := lift r ε
  map_add' p q := by
    apply restore_injective r
    funext n
    change restore r (lift r ε (p + q)) n =
      action (factorialPolynomial n ^ r) (lift r ε p n + lift r ε q n)
    rw [map_add]
    change restore r (lift r ε (p + q)) n =
      restore r (lift r ε p) n + restore r (lift r ε q) n
    simp only [restore_lift, smul_add]
  map_smul' c p := by
    apply restore_injective r
    funext n
    change restore r (lift r ε (c • p)) n =
      action (factorialPolynomial n ^ r) (c • lift r ε p n)
    rw [map_smul]
    change restore r (lift r ε (c • p)) n = c • restore r (lift r ε p) n
    rw [restore_lift, restore_lift, smul_comm]

@[simp] theorem lift_zero (r : ℕ) (ε : K) : lift r ε (0 : K[X]) = 0 :=
  (liftLinear r ε).map_zero

theorem lift_injective (r : ℕ) (ε : K) : Function.Injective (lift r ε) := by
  intro p q h
  simpa only [lift_initial] using congrFun h 0

/-- Lifting commutes with logarithmic differentiation, without a
restriction on the initial polynomial. -/
theorem lift_derivative (r : ℕ) (ε : K) (p : K[X]) :
    logDerivative (lift r ε p) = lift r ε (derivative p) := by
  apply restore_injective r
  rw [restore_logDerivative]
  funext n
  change derivative (restore r (lift r ε p) n) =
    restore r (lift r ε (derivative p)) n
  rw [restore_lift, restore_lift, map_smul]

theorem lift_iterate_derivative (r k : ℕ) (ε : K) (p : K[X]) :
    logDerivative^[k] (lift r ε p) = lift r ε (derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lift_derivative,
      Function.iterate_succ_apply']

theorem lift_solution_iff (r : ℕ) (ε : K) (p : K[X]) :
    BesselSolution r ε (lift r ε p) ↔ derivative^[r] p = 0 := by
  rw [bessel_iff_restored_geometric, lift_initial]
  exact and_iff_left (restore_lift r ε p)

/-- Every actual formal solution is the canonical lift of its initial
log polynomial. -/
theorem solution_eq_lift {r : ℕ} {ε : K} {f : LogSeries K}
    (hf : BesselSolution r ε f) : f = lift r ε (f 0) := by
  apply restore_injective r
  funext n
  rw [restore_lift]
  exact ((bessel_iff_restored_geometric r ε f).mp hf).2 n

/-- Divided powers normalize the Jordan chain of logarithmic
differentiation. -/
def dividedPower (a : ℕ) : K[X] := (a.factorial : K)⁻¹ • X ^ a

omit [CharZero K] in
@[simp] theorem dividedPower_zero : dividedPower (K := K) 0 = 1 := by
  simp [dividedPower]

theorem derivative_dividedPower_succ (a : ℕ) :
    derivative (dividedPower (K := K) (a + 1)) = dividedPower a := by
  rw [dividedPower, derivative_smul, derivative_X_pow_succ, ← smul_eq_C_mul,
    smul_smul, dividedPower]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  have ha : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_assoc, ← Nat.cast_succ, inv_mul_cancel₀ ha, mul_one]

omit [CharZero K] in
@[simp] theorem derivative_dividedPower_zero :
    derivative (dividedPower (K := K) 0) = 0 := by
  rw [dividedPower_zero, derivative_one]

omit [CharZero K] in
theorem dividedPower_derivative_vanishes {r a : ℕ} (ha : a < r) :
    derivative^[r] (dividedPower (K := K) a) = 0 := by
  rw [dividedPower, iterate_derivative_smul]
  rw [iterate_derivative_eq_zero (by simpa using ha), smul_zero]

/-- The canonical Frobenius coefficient with initial term `L^a / a!`.
The definition is useful at every index; it is a Bessel solution for
`a < r`. -/
def basisSeries (r : ℕ) (ε : K) (a : ℕ) : LogSeries K :=
  lift r ε (dividedPower a)

@[simp] theorem basisSeries_initial (r : ℕ) (ε : K) (a : ℕ) :
    basisSeries r ε a 0 = dividedPower a := lift_initial r ε _

theorem basisSeries_solution {r a : ℕ} (ε : K) (ha : a < r) :
    BesselSolution r ε (basisSeries r ε a) :=
  (lift_solution_iff r ε _).mpr (dividedPower_derivative_vanishes ha)

@[simp] theorem logDerivative_basisSeries_zero (r : ℕ) (ε : K) :
    logDerivative (basisSeries r ε 0) = 0 := by
  rw [basisSeries, lift_derivative, derivative_dividedPower_zero, lift_zero]

theorem logDerivative_basisSeries_succ (r a : ℕ) (ε : K) :
    logDerivative (basisSeries r ε (a + 1)) = basisSeries r ε a := by
  rw [basisSeries, lift_derivative, derivative_dividedPower_succ, basisSeries]

/-- The normalized Bessel coefficients are independent because their
initial log polynomials are distinct divided powers. -/
theorem basisSeries_linearIndependent (r : ℕ) (ε : K) :
    LinearIndependent K (fun a : Fin r => basisSeries r ε a.val) := by
  apply LinearIndependent.of_comp (f := (LinearMap.proj 0 : LogSeries K →ₗ[K] K[X]))
  simp only [Function.comp_def, LinearMap.proj_apply, basisSeries_initial]
  have h : LinearIndependent K (fun a : Fin r => (X : K[X]) ^ a.val) := by
    simpa only [Function.comp_def, Submodule.subtype_apply, degreeLT.basis_val] using
      (degreeLT.basis K r).linearIndependent.map' (degreeLT K r).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let u (a : Fin r) : Kˣ := Units.mk0 (a.val.factorial : K)⁻¹
    (inv_ne_zero (by exact_mod_cast a.val.factorial_ne_zero))
  have hu := h.units_smul u
  change LinearIndependent K (fun a : Fin r => u a • (X : K[X]) ^ a.val) at hu
  simpa only [Units.smul_def, u, Units.val_mk0, dividedPower] using hu

theorem derivative_vanishes_iff_degreeLT (r : ℕ) (p : K[X]) :
    derivative^[r] p = 0 ↔ p ∈ degreeLT K r := by
  rw [iterate_derivative_zero_iff, mem_degreeLT]
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, false_or]
    exact natDegree_lt_iff_degree_lt hp

/-- The complete formal Bessel solution space, represented by the
linear lift of initial polynomials of degree less than `r`. -/
def solutionSpace (r : ℕ) (ε : K) : Submodule K (LogSeries K) :=
  LinearMap.range ((liftLinear r ε).comp (degreeLT K r).subtype)

/-- Membership in the constructed vector space is equivalent to the
actual coefficient equation, with no extra formal-solution hypothesis. -/
theorem mem_solutionSpace_iff (r : ℕ) (ε : K) (f : LogSeries K) :
    f ∈ solutionSpace r ε ↔ BesselSolution r ε f := by
  constructor
  · rintro ⟨p, rfl⟩
    apply (lift_solution_iff r ε p.val).mpr
    exact (derivative_vanishes_iff_degreeLT r p.val).mpr p.prop
  · intro hf
    refine ⟨⟨f 0, (derivative_vanishes_iff_degreeLT r (f 0)).mp (bessel_origin hf)⟩, ?_⟩
    exact (solution_eq_lift hf).symm

instance solutionSpace_finite (r : ℕ) (ε : K) :
    FiniteDimensional K (solutionSpace r ε) :=
  Module.Finite.range ((liftLinear r ε).comp (degreeLT K r).subtype)

/-- There are exactly `r` independent formal logarithmic Bessel
solutions, including the zero-dimensional case `r = 0`. -/
theorem solutionSpace_finrank (r : ℕ) (ε : K) :
    Module.finrank K (solutionSpace r ε) = r := by
  rw [solutionSpace, LinearMap.finrank_range_of_inj]
  · exact (degreeLTEquiv K r).finrank_eq.trans (Module.finrank_fin_fun K)
  · exact (lift_injective r ε).comp Subtype.val_injective

/-- The normalized coefficient series form a complete basis of the
formal Bessel solution space in every exponent. -/
theorem solutionSpace_eq_span (r : ℕ) (ε : K) :
    solutionSpace r ε =
      Submodule.span K (Set.range (fun a : Fin r => basisSeries r ε a.val)) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact (mem_solutionSpace_iff r ε _).mpr (basisSeries_solution ε a.isLt)
  · rw [finrank_span_eq_card (basisSeries_linearIndependent r ε),
      Fintype.card_fin, solutionSpace_finrank]

end
end BinomialPowerSums.SeedBesselBasisContinuation
