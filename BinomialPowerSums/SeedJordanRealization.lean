import BinomialPowerSums.SeedJordanBounded
import BinomialPowerSums.FifthComplexField

/-!
# Realization of bounded logarithmic series in the differential field

The coefficient of each power of the logarithm is a Taylor series in
`x`, hence a Laurent coefficient. The uniform bound makes the resulting
expression a polynomial in the logarithm. We use its natural inclusion
into the logarithmic rational function field.
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial FifthComplex QuarticJet.Frobenius PrimeJet CompanionJets
  SeedFactorialContinuation SeedScalarTaylorContinuation SeedJetEvaluation
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

local instance seedJordanRealizationCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- Bounded logarithmic series form a vector subspace. -/
def boundedSpace : Submodule ℂ (LogSeries ℂ) where
  carrier := {f | Bounded f}
  zero_mem' := bounded_zero
  add_mem' := Bounded.add
  smul_mem' a _ h := Bounded.smul h a

/-- The `i`th logarithmic coefficient, as a Taylor series in `x`. -/
def slice (i : ℕ) : LogSeries ℂ →ₗ[ℂ] ℂ⟦X⟧ where
  toFun f := PowerSeries.mk fun n => (f n).coeff i
  map_add' f g := by ext n; simp
  map_smul' a f := by ext n; simp

theorem coeff_slice (f : LogSeries ℂ) (n i : ℕ) :
    PowerSeries.coeff n (slice i f) = (f n).coeff i := PowerSeries.coeff_mk n (fun m => (f m).coeff i)

theorem slice_zero {f : LogSeries ℂ} {i : ℕ} (hf : ∀ n, (f n).coeff i = 0) :
    slice i f = 0 := by
  ext n
  rw [coeff_slice, hf, map_zero]

private theorem polynomial_exists (f : boundedSpace) :
    ∃ p : L[X], ∀ i, p.coeff i = emb (slice i f.val) := by
  obtain ⟨k,hk⟩ := f.prop
  refine ⟨∑ i ∈ Finset.range k, C (emb (slice i f.val)) * X ^ i, fun i => ?_⟩
  by_cases hi : i < k
  · simp [finsetSum_coeff,hi]
  · rw [slice_zero (fun n => hk n i (by omega)), map_zero]
    simp [finsetSum_coeff,hi]

/-- Polynomial realization before adjoining logarithmic fractions. -/
def asPolynomial : boundedSpace →ₗ[ℂ] L[X] where
  toFun f := (polynomial_exists f).choose
  map_add' f g := by
    ext i : 1
    rw [coeff_add, (polynomial_exists _).choose_spec, (polynomial_exists f).choose_spec,
      (polynomial_exists g).choose_spec, Submodule.coe_add, map_add, map_add]
  map_smul' a f := by
    ext i : 1
    rw [coeff_smul, (polynomial_exists _).choose_spec, (polynomial_exists f).choose_spec,
      Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
    ext n
    change ((a • slice i f.val : ℂ⟦X⟧) : L).coeff n =
      (a • (slice i f.val : L)).coeff n
    rw [HahnSeries.coeff_smul, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
      PowerSeries.coeff_smul]
    split <;> simp

/-- Linear extension by a projection onto the bounded subspace. Only
values on that subspace enter the realization theorems. -/
def poly : LogSeries ℂ →ₗ[ℂ] L[X] := asPolynomial.comp boundedSpace.subtype.leftInverse

variable {f g : LogSeries ℂ}

theorem poly_coeff (hf : Bounded f) (i : ℕ) : (poly f).coeff i = emb (slice i f) := by
  let v : boundedSpace := ⟨f,hf⟩
  have hi : boundedSpace.subtype.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr boundedSpace.subtype_injective
  change (asPolynomial (boundedSpace.subtype.leftInverse (boundedSpace.subtype v))).coeff i = _
  rw [LinearMap.leftInverse_apply_of_inj hi]
  exact (polynomial_exists v).choose_spec i

theorem coefficient_complex (a : ℂ) :
    algebraMap ℂ E a = coefficient (algebraMap ℂ L a) := by
  change algebraMap ℂ E a = algebraMap L E (algebraMap ℂ L a)
  exact IsScalarTower.algebraMap_apply ℂ L E a

local notation "toField" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

/-- The bounded-series inclusion into the logarithm field, extended
linearly to all arrays for convenience in sums. -/
def realize : LogSeries ℂ →ₗ[ℂ] E where
  toFun f := toField (poly f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' a f := by
    have hs : poly (a • f) = C (algebraMap ℂ L a) * poly f := by
      rw [poly, LinearMap.comp_apply, LinearMap.comp_apply, map_smul]
      ext i n
      change ((polynomial_exists _).choose.coeff i).coeff n = _
      rw [coeff_C_mul, (polynomial_exists _).choose_spec]
      let v := boundedSpace.subtype.leftInverse f
      have hp : (asPolynomial v).coeff i = emb (slice i v.val) :=
        (polynomial_exists v).choose_spec i
      rw [hp, Submodule.coe_smul_of_tower, map_smul, LaurentSeries.algebraMap_apply,
        HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
      change ((a • slice i v.val : ℂ⟦X⟧) : L).coeff n = a * (slice i v.val : L).coeff n
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, PowerSeries.coeff_smul]
      split <;> simp
    rw [RingHom.id_apply, hs, Algebra.smul_def, map_mul, RatFunc.algebraMap_C,
      coefficient_complex]
    rfl

theorem realize_eq (f : LogSeries ℂ) : realize f = toField (poly f) := rfl

theorem realization_polynomial {k : ℕ} (h : ∀ n i, k ≤ i → (f n).coeff i = 0) :
    ∃ p : L[X], realize f = toField p ∧ ∀ i, k ≤ i → p.coeff i = 0 := by
  refine ⟨poly f, rfl, fun i hi => ?_⟩
  rw [poly_coeff ⟨k,h⟩, slice_zero (fun n => h n i hi), map_zero]

theorem realize_inj (hf : Bounded f) (hg : Bounded g) : realize f = realize g ↔ f = g := by
  refine ⟨fun he => ?_, congrArg realize⟩
  have hp : poly f = poly g := RatFunc.algebraMap_injective L he
  funext n
  ext i
  have hi := congrArg (fun p : L[X] => p.coeff i) hp
  rw [poly_coeff hf, poly_coeff hg] at hi
  rw [← coeff_slice, ← coeff_slice, emb_injective hi]

theorem realize_zero_iff (hf : Bounded f) : realize f = 0 ↔ f = 0 := by
  simpa only [map_zero] using realize_inj hf bounded_zero

theorem realize_constant (u : ℕ → ℂ) :
    realize (constantSeries u) = embed (PowerSeries.mk u) := by
  have hp : poly (constantSeries u) = C (emb (PowerSeries.mk u)) := by
    ext i : 1
    rw [poly_coeff (bounded_constant u)]
    by_cases hi : i = 0
    · subst i
      rw [coeff_C_zero]
      congr 1
      ext n
      rw [coeff_slice, constantSeries_apply, coeff_C_zero, PowerSeries.coeff_mk]
    · rw [coeff_C, if_neg hi, slice_zero (fun n => by simp [coeff_C, hi]), map_zero]
  rw [realize_eq, hp, RatFunc.algebraMap_C]
  rfl

theorem realize_move (hf : Bounded f) :
    realize (move f) = coefficient QuarticJet.x * realize f := by
  have hs (i : ℕ) : slice i (move f) = PowerSeries.X * slice i f := by
    ext n
    rw [coeff_slice]
    change (shift 1 f n).coeff i = _
    cases n <;> simp [shift, coeff_slice]
  have hp : poly (move f) = C QuarticJet.x * poly f := by
    ext i : 1
    rw [poly_coeff hf.move, hs, map_mul, coeff_C_mul, poly_coeff hf]
    rfl
  rw [realize_eq, hp, map_mul, RatFunc.algebraMap_C]
  rfl

end
end BinomialPowerSums.SeedJordan
