import BinomialPowerSums.RankOne
import BinomialPowerSums.RationalParameterDerivative
import BinomialPowerSums.RelativeGeometricFiltration
import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.MinimalAperySpace
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # A finite étale model for the exponent-two periods

The two seed sequences are the central binomial coefficients. Their generating
function satisfies `(1 - 4X) F² = 1`. Adjoining its distinguished Laurent
expansion gives a finite étale scheme over ℚ(z). Every rational representative
of the rank-one recurrence, including every finite modification, belongs to
the degree-zero relative de Rham cohomology of this same scheme.
-/

namespace BinomialPowerSums.CentralBinomialGeometry

open PowerSeries
open scoped PowerSeries LaurentSeries Polynomial RatFunc HahnSeries

noncomputable section

abbrev Base := RatFunc ℚ
abbrev Expansion := LaurentSeries ℚ

/-- The branch of the central binomial function with constant term one. -/
def seed : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (n.centralBinom : ℚ)

theorem seed_differential : (1 - 4 * X) * derivative ℚ seed = 2 * seed := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  simp only [map_sub]
  cases n with
  | zero => norm_num [seed, coeff_derivative, ← map_ofNat PowerSeries.C, coeff_C_mul,
      coeff_zero_X_mul, Nat.centralBinom, map_ofNat]
  | succ n =>
    rw [← map_ofNat PowerSeries.C 4, coeff_C_mul, coeff_succ_X_mul,
      ← map_ofNat PowerSeries.C 2, coeff_C_mul]
    simp only [coeff_derivative, seed, coeff_mk]
    have h : ((n+1:ℕ)+1 : ℚ) * (((n+1)+1).centralBinom : ℚ) =
        2*(2*((n+1:ℕ):ℚ)+1)*((n+1).centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (n+1)
    push_cast at *
    linarith

/-- The quadratic equation in the ring of formal power series. -/
theorem seed_quadratic : (1 - 4 * X) * seed ^ 2 = 1 := by
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := (derivative ℚ).map_natCast 4
  apply PowerSeries.derivative.ext
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      d4, derivative_X, smul_eq_mul, nsmul_eq_mul]
    linear_combination 2 * seed * seed_differential
  · simp [seed]

def branch : Expansion := HahnSeries.ofPowerSeries ℤ ℚ seed

/-- The function field of the branch as a subfield of formal Laurent series. -/
def cover : IntermediateField Base Expansion := IntermediateField.adjoin Base {branch}

private theorem branch_integral : IsIntegral Base branch := by
  have eqn : algebraMap Base Expansion (1 - 4 * RatFunc.X) * branch ^ 2 = 1 := by
    simpa only [map_sub, map_one, map_mul, map_ofNat, map_pow, RatFunc.coe_X,
      HahnSeries.ofPowerSeries_X, branch] using congrArg (HahnSeries.ofPowerSeries ℤ ℚ) seed_quadratic
  have he : branch ^ 2 = algebraMap Base Expansion ((1 - 4 * RatFunc.X)⁻¹) := by
    rw [map_inv₀, eq_comm, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left eqn
  exact IsIntegral.of_pow (by decide : 0 < 2) (he ▸ isIntegral_algebraMap)

instance : FiniteDimensional Base cover :=
  IntermediateField.finiteDimensional_adjoin (S := {branch}) (by simpa using branch_integral)

instance : Algebra.Etale Base cover where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable _ _
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- Relative one-forms on this cover vanish. Every regular function is a
degree-zero de Rham class. -/
theorem cover_relative_differential (f : cover) : KaehlerDifferential.D Base cover f = 0 :=
  Subsingleton.elim _ _

/-- In the affine de Rham complex, degree-zero cohomology is the kernel
of the universal relative derivation. On this cover it is the whole field. -/
theorem deRhamH0_eq_univ :
    {f : cover | KaehlerDifferential.D Base cover f = 0} = Set.univ :=
  Set.eq_univ_of_forall cover_relative_differential

open AlgebraicGeometry CategoryTheory in
theorem cover_smooth_proper :
    let f := Spec.map (CommRingCat.ofHom (algebraMap Base cover))
    Etale f ∧ Smooth f ∧ IsProper f := by
  intro f
  have hfin : (algebraMap Base cover).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have het : (algebraMap Base cover).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr hfin
  have : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr het
  exact ⟨inferInstance, inferInstance, inferInstance⟩

local instance (priority := 2500) algBaseExpansion : Algebra Base Expansion := RatFunc.liftAlgebra ℚ Expansion
local instance (priority := 2500) algBaseCover : Algebra Base cover :=
  IntermediateField.algebra' cover
local instance (priority := 2500) algRatCover : Algebra ℚ cover := DivisionRing.toRatAlgebra
local instance (priority := 2500) modRatExpansion : Module ℚ Expansion := Algebra.toModule
local instance (priority := 2500) modRatCover : Module ℚ cover := Algebra.toModule

local instance (priority := 2000) ratTower (A B : Type*) [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra A B] : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

local instance : Algebra.FormallyEtale (Polynomial ℚ) Base :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial ℚ))
local instance : Algebra.FormallyEtale ℚ⟦X⟧ Expansion :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ⟦X⟧)

open RelativePeriodAlgebra

/-- The derivation d/dz on the parameter field. -/
def baseDerivative : Derivation ℚ Base Base := liftEtale Base (Polynomial.derivative' (R := ℚ))

/-- The formal derivative of Laurent expansions, obtained by the quotient rule
from the power-series derivative. -/
def expansionDerivative : Derivation ℚ Expansion Expansion := liftEtale Expansion (derivative ℚ)

/-- The degree-zero Gauss–Manin connection on this finite étale cover is the
unique lift of the parameter derivation, by étale base change for absolute
Kähler differentials. -/
def coverDerivative : Derivation ℚ cover cover := liftEtale cover baseDerivative

private theorem expansionDerivative_polynomial (p : Polynomial ℚ) :
    expansionDerivative (algebraMap (Polynomial ℚ) Expansion p) =
    algebraMap (Polynomial ℚ) Expansion p.derivative := by
  change expansionDerivative (algebraMap ℚ⟦X⟧ Expansion (p : ℚ⟦X⟧)) =
    algebraMap ℚ⟦X⟧ Expansion (p.derivative : ℚ⟦X⟧)
  rw [expansionDerivative, liftEtale_algebraMap, derivative_coe]

theorem expansionDerivative_rational (a : Base) :
    expansionDerivative (algebraMap Base Expansion a) =
      algebraMap Base Expansion (baseDerivative a) := by
  let u := expansionDerivative.compAlgebraMap Base
  let v := (Algebra.linearMap Base Expansion).compDer baseDerivative
  have he : u = v := by
    apply etale_derivation_ext (A := Polynomial ℚ) Base
    intro p
    change expansionDerivative (algebraMap Base Expansion (algebraMap (Polynomial ℚ) Base p)) =
      algebraMap Base Expansion (baseDerivative (algebraMap (Polynomial ℚ) Base p))
    rw [baseDerivative, liftEtale_algebraMap, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    exact expansionDerivative_polynomial p
  exact DFunLike.congr_fun he a

/-- Evaluation of a class at the chosen branch intertwines the algebraic
connection and the actual derivative of its Laurent expansion. -/
theorem cover_horizontal (a : cover) :
    expansionDerivative (a : Expansion) = (coverDerivative a : Expansion) := by
  let u := expansionDerivative.compAlgebraMap cover
  let v := (Algebra.linearMap cover Expansion).compDer coverDerivative
  have he : u = v := by
    apply etale_derivation_ext (A := Base) cover
    intro p
    change expansionDerivative (algebraMap Base Expansion p) =
      ((coverDerivative (algebraMap Base cover p)) : Expansion)
    rw [coverDerivative, liftEtale_algebraMap]
    exact expansionDerivative_rational p
  exact DFunLike.congr_fun he a

private theorem tail_expansion (N : ℕ) (u : ℕ → ℚ) (hu : CentralSolutionFrom N u) :
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) ∈ cover := by
  obtain ⟨c, hc, _⟩ := (centralSolutionFrom_iff N u).mp hu
  let f := PowerSeries.mk u - C c * seed
  let p := trunc N f
  have hp : (p : ℚ⟦X⟧) = f := by
    ext n
    simp only [p, Polynomial.coeff_coe, coeff_trunc]
    split_ifs with h
    · rfl
    · simp [f, seed, coeff_C_mul, hc n (Nat.le_of_not_gt h)]
  have hs : PowerSeries.mk u = (p : ℚ⟦X⟧) + C c * seed := by rw [hp]; simp [f]
  rw [hs, map_add, map_mul]
  apply cover.add_mem
  · have hh := cover.algebraMap_mem (algebraMap (Polynomial ℚ) Base p)
    change ((p : Base) : Expansion) ∈ cover at hh
    exact (RatFunc.coe_coe p).symm ▸ hh
  · apply cover.mul_mem
    · have hh := cover.algebraMap_mem (algebraMap (Polynomial ℚ) Base (Polynomial.C c))
      change ((Polynomial.C c : Base) : Expansion) ∈ cover at hh
      have hmem : (((Polynomial.C c : Polynomial ℚ) : ℚ⟦X⟧) : Expansion) ∈ cover :=
        (RatFunc.coe_coe (Polynomial.C c)).symm ▸ hh
      simpa only [Polynomial.coe_C] using hmem
    · exact IntermediateField.mem_adjoin_simple_self Base branch

private theorem iterate_comparison (a : cover) (f : ℚ⟦X⟧)
    (ha : (a : Expansion) = HahnSeries.ofPowerSeries ℤ ℚ f) (n : ℕ) :
    ((coverDerivative^[n]) a : Expansion) =
      HahnSeries.ofPowerSeries ℤ ℚ (((derivative ℚ)^[n]) f) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← cover_horizontal, ih]
    exact liftEtale_algebraMap Expansion (derivative ℚ) _

/-- A single degree-zero class on the finite étale model represents all
successive derivatives of each rational solution, including arbitrary
finite changes of its coefficients. -/
theorem central_period_comparison (N : ℕ) (u : ℕ → ℚ) (hu : CentralSolutionFrom N u) :
    ∃ a : cover, ∀ n : ℕ,
      ((coverDerivative^[n]) a : Expansion) =
        HahnSeries.ofPowerSeries ℤ ℚ (((derivative ℚ)^[n]) (PowerSeries.mk u)) := by
  exact ⟨⟨_, tail_expansion N u hu⟩, iterate_comparison _ _ rfl⟩

attribute [local instance] rationalParameter

/-- The connection on the functions of the finite étale cover, all of which
are degree-zero relative de Rham classes. -/
def coverConnection : PeriodSubquotient.Connection Base cover where
  deriv := coverDerivative.toLinearMap.toAddMonoidHom
  leibniz k x := by
    change coverDerivative (k • x) = _
    rw [Algebra.smul_def, Derivation.leibniz, coverDerivative, liftEtale_algebraMap]
    change _ = algebraMap Base cover (baseDerivative k) * x +
      algebraMap Base cover k * liftEtale cover baseDerivative x
    simp [mul_comm, add_comm]

/-- Differentiation on the field of Laurent expansions. -/
def expansionConnection : PeriodSubquotient.Connection Base Expansion where
  deriv := expansionDerivative.toLinearMap.toAddMonoidHom
  leibniz k x := by
    change expansionDerivative (k • x) = _
    rw [Algebra.smul_def, Derivation.leibniz, expansionDerivative_rational]
    change _ = algebraMap Base Expansion (baseDerivative k) * x +
      algebraMap Base Expansion k * expansionDerivative x
    simp [mul_comm, add_comm]

/-- The differential module generated by the period is realized as a
differential submodule of degree-zero cohomology, via the chosen embedding. -/
def Realized (u : ℕ → ℚ) : Prop :=
  ∃ a : cover,
    (a : Expansion) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) ∧
    (coverConnection.cyclic a).map cover.val.toLinearMap =
      expansionConnection.cyclic (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u))

theorem central_geometric_origin (N : ℕ) (u : ℕ → ℚ) (hu : CentralSolutionFrom N u) :
    Realized u := by
  obtain ⟨a, ha⟩ := central_period_comparison N u hu
  have hv : (a : Expansion) = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) := ha 0
  refine ⟨a, hv, ?_⟩
  rw [← hv]
  exact PeriodSubquotient.cyclic_map coverConnection expansionConnection cover.val.toLinearMap
    (fun x ↦ (cover_horizontal x).symm) a

open Filter FactorCriterion in
/-- Every rational representative for any least-order ordinary recurrence
at exponent two has geometric origin on this same finite étale model. -/
theorem ordinary_two_geometric_origin {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary 2 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary 2 n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    Realized u := by
  obtain ⟨c, hc⟩ := (AperySpace.ordinary_minimal_solution_iff (s := 1) Q hl hm hf u).mp hu
  have h : (fun n ↦ ∑ j : Fin 1, c j * Companions.ordinaryCompanion 2 j.val n) =ᶠ[atTop] u :=
    Germ.coe_eq.mp hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have he (n : ℕ) (hn : N ≤ n) : u n = c 0 * (n.centralBinom : ℚ) := by
    simpa [Fin.sum_univ_one, Companions.ordinaryCompanion_zero, ordinary_two] using (hN n hn).symm
  apply central_geometric_origin N u
  intro n hn
  rw [he n hn, he (n+1) (by omega)]
  have central : ((n : ℚ)+1) * ((n+1).centralBinom : ℚ) =
      2*(2*(n : ℚ)+1)*(n.centralBinom : ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  linear_combination (c 0) * central

open FactorCriterion in
/-- The signed exponent-two sequence has the same finite étale model,
including for arbitrary finite changes of a rational representative. -/
theorem alternating_two_geometric_origin {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating 2 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating 2 n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    Realized u := by
  have h : (fun n ↦ (ordinary 2 n : ℂ)) = (fun n ↦ (alternating 2 n : ℂ)) := by
    funext n
    simp [ordinary_two, alternating_two]
  exact ordinary_two_geometric_origin Q hl (h ▸ hm) (h ▸ hf) u hu

/-- The same relative de Rham class computes the full rational differential
annihilator, with arbitrary poles allowed among the operator coefficients. -/
theorem Realized.rational_annihilator {u : ℕ → ℚ} (h : Realized u) :
    ∃ a : cover, ∀ {μ : ℕ} (R : Fin (μ+1) → Base),
      DifferentialBound.RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        ∑ i, R i • ((coverDerivative^[i.val]) a) = 0 := by
  obtain ⟨a, ha, _⟩ := h
  have jets := iterate_comparison a (PowerSeries.mk u) ha
  refine ⟨a, fun {μ} R ↦ ?_⟩
  rw [← (map_eq_zero_iff cover.val cover.val.injective), map_sum]
  change (∑ i, _ * _ = 0) ↔ ∑ i, (cover.val (R i • ((coverDerivative^[i.val]) a))) = 0
  simp only [Algebra.smul_def, map_mul, AlgHom.commutes, IntermediateField.coe_val, jets]

/-- On a smooth affine algebra, degree-zero relative de Rham cohomology
consists of functions killed by the universal relative differential.
There are no boundaries in degree zero. -/
def affineDeRhamH0 (K A : Type*) [Field K] [CommRing A] [Algebra K A] : Submodule K A :=
  LinearMap.ker (KaehlerDifferential.D K A).toLinearMap

/-- The relative one-forms of a formally unramified algebra vanish, so
forgetting the cocycle condition identifies its degree-zero classes with
all of its functions. -/
def affineDeRhamH0Equiv (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FormallyUnramified K A] : affineDeRhamH0 K A ≃ₗ[K] A :=
  LinearEquiv.ofBijective (affineDeRhamH0 K A).subtype
    ⟨Subtype.val_injective, fun a ↦ ⟨⟨a, Subsingleton.elim _ _⟩, rfl⟩⟩

/-- The Gauss–Manin connection on the actual degree-zero cocycles of the
finite étale cover is the restriction of the lifted parameter derivation. -/
def deRhamH0Connection : PeriodSubquotient.Connection Base (affineDeRhamH0 Base cover) :=
  coverConnection.restrict _ (fun x _ ↦ cover_relative_differential (coverConnection.deriv x))

/-- The canonical identification of degree-zero cohomology with this
function field commutes with the parameter derivative. -/
theorem deRhamH0Equiv_horizontal :
    deRhamH0Connection.Horizontal coverConnection (affineDeRhamH0Equiv Base cover).toLinearMap :=
  fun _ ↦ rfl

/-- Expansion along the chosen formal branch is a faithful horizontal
evaluation of the actual degree-zero de Rham group. -/
theorem deRhamH0_expansion :
    let e := cover.val.toLinearMap.comp (affineDeRhamH0Equiv Base cover).toLinearMap
    Function.Injective e ∧ deRhamH0Connection.Horizontal expansionConnection e :=
  ⟨cover.val.injective.comp (affineDeRhamH0Equiv Base cover).injective,
   fun x ↦ (cover_horizontal x.val).symm⟩

/-- On this cover every realized series comes from an actual degree-zero
class. Expansion identifies the cyclic submodule of that class with the
cyclic module generated by the series. -/
theorem Realized.deRhamH0 {u : ℕ → ℚ} (h : Realized u) :
    ∃ a : affineDeRhamH0 Base cover,
      let e := cover.val.toLinearMap.comp (affineDeRhamH0Equiv Base cover).toLinearMap
      e a = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) ∧
      (deRhamH0Connection.cyclic a).map e =
        expansionConnection.cyclic (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u)) := by
  obtain ⟨x, hx, _⟩ := h
  let a : affineDeRhamH0 Base cover := ⟨x, cover_relative_differential x⟩
  refine ⟨a, hx, ?_⟩
  rw [← hx]
  exact PeriodSubquotient.cyclic_map deRhamH0Connection expansionConnection _
    deRhamH0_expansion.2 a

end
end BinomialPowerSums.CentralBinomialGeometry
