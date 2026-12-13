import BinomialPowerSums.FifthConifoldSeed
import BinomialPowerSums.FormalLogExtension
import BinomialPowerSums.PrimeJetResidue

/-!
# The fifth-power conifold solution in a differential field

The four constructed formal solutions embed into `ℂ((x))(log x)`. The
derivative is first `d/dx`, and the original parameter derivative is
`d/dz=32 d/dx`, because `x=32z-1`. The logarithm translation is an actual
field automorphism commuting with both derivations. Its variation on the
constructed logarithmic solution is nonzero and its second variation is
zero. No analytic continuation or global Galois-group statement is used.
-/

namespace BinomialPowerSums.FifthLocal.ConifoldField

open Polynomial PowerSeries PrimeJet CompanionJets
open scoped LaurentSeries RatFunc Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

abbrev Laurent := LaurentSeries ℂ
local instance : Differential Laurent := ⟨laurentD⟩
local instance : CharZero Laurent :=
  charZero_of_injective_algebraMap (algebraMap ℂ Laurent).injective

abbrev Field := FormalLog.Extension Laurent
abbrev coefficient : Laurent →+* Field := algebraMap Laurent Field

def embed : PowerSeries ℂ →+* Field := coefficient.comp PrimeJet.emb
def logarithm : Field := RatFunc.X
def x : Field := embed PowerSeries.X

theorem embed_injective : Function.Injective embed :=
  coefficient.injective.comp PrimeJet.emb_injective

theorem embed_smul (c : ℂ) (f : PowerSeries ℂ) : embed (c • f) = c • embed f := by
  rw [PowerSeries.smul_eq_C_mul,map_mul,Algebra.smul_def]
  congr 1

/-- Faithful embedding of a formal expression with at most one logarithm. -/
def pairMap : FormalLog.Pair ℂ →ₗ[ℂ] Field where
  toFun p := embed p.1 + embed p.2 * logarithm
  map_add' p q := by simp [add_mul,add_add_add_comm]
  map_smul' c p := by simp [embed_smul,smul_add]

theorem pairMap_injective : Function.Injective pairMap := by
  have hz : ∀ p : FormalLog.Pair ℂ, pairMap p = 0 → p = 0 := by
    intro p hp
    have he : (Polynomial.C (PrimeJet.emb p.1) +
        Polynomial.C (PrimeJet.emb p.2)*Polynomial.X : Polynomial Laurent) = 0 := by
      apply IsFractionRing.injective (Polynomial Laurent) Field
      simpa [pairMap,embed,RingHom.comp_apply,logarithm,RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] using hp
    have h0 := congrArg (fun P : Polynomial Laurent => P.coeff 0) he
    have h1 := congrArg (fun P : Polynomial Laurent => P.coeff 1) he
    have hp0 : p.1 = 0 := PrimeJet.emb_injective (by simpa using h0)
    have hp1 : p.2 = 0 := PrimeJet.emb_injective (by simpa using h1)
    exact Prod.ext hp0 hp1
  intro p q he
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,he,sub_self]

/-- Derivative with respect to the local coordinate. -/
def localDerivative : Derivation ℤ Field Field :=
  FormalLog.derivative Laurent (PrimeJet.emb PowerSeries.X)⁻¹

/-- Derivative with respect to the original parameter `z`. -/
def originalDerivative : Derivation ℤ Field Field := (32 : Field) • localDerivative

def euler : Derivation ℤ Field Field := x • localDerivative

theorem localDerivative_embed (f : PowerSeries ℂ) :
    localDerivative (embed f) = embed (PowerSeries.derivative ℂ f) := by
  rw [localDerivative,embed,RingHom.comp_apply,FormalLog.derivative_coefficient]
  exact congrArg coefficient (PrimeJet.deriv_emb f)

theorem localDerivative_x : localDerivative x = 1 := by
  rw [x,localDerivative_embed,PowerSeries.derivative_X,map_one]

theorem x_ne_zero : x ≠ 0 :=
  (map_ne_zero_iff _ embed_injective).mpr PowerSeries.X_ne_zero

theorem euler_embed (f : PowerSeries ℂ) :
    euler (embed f) = embed (PowerSeries.X * PowerSeries.derivative ℂ f) := by
  rw [euler,Derivation.smul_apply,smul_eq_mul,localDerivative_embed,x,map_mul]

theorem euler_logarithm : euler logarithm = 1 := by
  rw [euler,Derivation.smul_apply,smul_eq_mul,localDerivative,logarithm,
    FormalLog.derivative_log,map_inv₀]
  simpa only [x,embed,RingHom.comp_apply] using mul_inv_cancel₀ x_ne_zero

theorem euler_pairMap (p : FormalLog.Pair ℂ) :
    euler (pairMap p) = pairMap (FormalLog.theta p) := by
  simp only [pairMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,Derivation.leibniz,
    euler_embed,euler_logarithm,smul_eq_mul,mul_one,FormalLog.theta,map_mul]
  ring

noncomputable def fallingEuler : ℕ → Field → Field
  | 0, y => y
  | n+1, y => euler (fallingEuler n y) - n*fallingEuler n y

theorem fallingEuler_pairMap (n : ℕ) (p : FormalLog.Pair ℂ) :
    fallingEuler n (pairMap p) = pairMap (FormalLog.fallingTheta n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fallingEuler,ih,euler_pairMap,FormalLog.fallingTheta,map_sub,map_smul]
    simp [Algebra.smul_def]

/-- The same normalized Euler operator, now in an actual differential field. -/
def equation (y : Field) : Field :=
  ∑ i : Fin 5, embed (localCoefficients (K := ℂ) i : PowerSeries ℂ)*fallingEuler i.val y

theorem equation_pairMap (p : FormalLog.Pair ℂ) :
    equation (pairMap p) = pairMap (FormalLog.operator localCoefficients p) := by
  simp only [equation]
  simp_rw [fallingEuler_pairMap]
  simp only [FormalLog.operator,pairMap,LinearMap.coe_mk,
    AddHom.coe_mk,map_sum,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul]
  ring

def solution : Field :=
  pairMap (FormalLog.ofCoefficients (logarithmicSolution : (ℕ → ℂ) × (ℕ → ℂ)))

theorem solution_equation : equation solution = 0 := by
  rw [solution,equation_pairMap,constructed_logarithmic_solution,map_zero]

theorem fallingEuler_derivatives (n : ℕ) (y : Field) :
    fallingEuler n y = x^n * (localDerivative^[n]) y := by
  induction n with
  | zero => simp [fallingEuler]
  | succ n ih =>
    rw [fallingEuler,ih,euler,Derivation.smul_apply,smul_eq_mul,
      Derivation.leibniz,Derivation.leibniz_pow,localDerivative_x]
    simp only [smul_eq_mul,nsmul_eq_mul,mul_one,Function.iterate_succ_apply']
    cases n with
    | zero => simp
    | succ n => simp [pow_succ,Nat.cast_add,Nat.cast_one]; ring

theorem originalDerivative_iterate (n : ℕ) (y : Field) :
    (originalDerivative^[n]) y = 32^n * (localDerivative^[n]) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : localDerivative (32 : Field) = 0 := by
      simpa only [Nat.cast_ofNat] using localDerivative.map_natCast 32
    rw [Function.iterate_succ_apply',ih,originalDerivative,Derivation.smul_apply,
      smul_eq_mul,Derivation.leibniz]
    simp only [Derivation.leibniz_pow,hc,smul_eq_mul,Function.iterate_succ_apply',pow_succ]
    ring

/-- The original ordinary operator evaluated at `z=(x+1)/32`, with its
original derivative `d/dz`. -/
def ordinaryEquation (y : Field) : Field :=
  ∑ i : Fin 5, embed
    ((ordinaryPolynomials (K := ℂ) i).comp
      (Polynomial.C (1/32)*(Polynomial.X+1)) : PowerSeries ℂ)*
        (originalDerivative^[i.val]) y

theorem equation_normalization (y : Field) :
    equation y = 65536*x^3*ordinaryEquation y := by
  rw [equation,ordinaryEquation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fallingEuler_derivatives,originalDerivative_iterate]
  have hc := congrArg (fun P : Polynomial ℂ => embed (P : PowerSeries ℂ))
    (coordinate_change_polynomial (K := ℂ) i)
  have h65536 : ((65536 : Polynomial ℂ) : PowerSeries ℂ) = 65536 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 65536
  have h32 : ((32 : Polynomial ℂ) : PowerSeries ℂ) = 32 :=
    map_ofNat Polynomial.coeToPowerSeries.ringHom 32
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,h65536,h32,
    map_mul,map_pow,map_ofNat] at hc
  change embed (localCoefficients (K := ℂ) i : PowerSeries ℂ)*x^i.val =
    65536*x^3*32^i.val*embed
      ((ordinaryPolynomials (K := ℂ) i).comp
        (Polynomial.C (1/32)*(Polynomial.X+1)) : PowerSeries ℂ) at hc
  rw [← mul_assoc,hc]
  ring

/-- The constructed logarithmic solution is annihilated by the certified
ordinary fifth-power operator in the original parameter. -/
theorem solution_ordinary_equation : ordinaryEquation solution = 0 := by
  have hh := solution_equation
  rw [equation_normalization] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ x_ne_zero))

def turn : Field ≃ₐ[Laurent] Field := FormalLog.turn Laurent

@[simp] theorem turn_embed (f : PowerSeries ℂ) : turn (embed f) = embed f :=
  FormalLog.turn_coefficient Laurent (PrimeJet.emb f)

@[simp] theorem turn_logarithm : turn logarithm = logarithm+1 :=
  FormalLog.turn_log Laurent

theorem turn_differential (y : Field) : localDerivative (turn y) = turn (localDerivative y) :=
  FormalLog.derivative_turn Laurent (PrimeJet.emb PowerSeries.X)⁻¹ y

theorem turn_original_differential (y : Field) :
    originalDerivative (turn y) = turn (originalDerivative y) := by
  simp only [originalDerivative,Derivation.smul_apply,smul_eq_mul,turn_differential,
    map_mul,map_ofNat]

/-- The nonzero first variation is the explicitly constructed Taylor solution. -/
theorem first_variation : turn solution-solution =
    embed (PowerSeries.mk (logCoefficient : ℕ → ℂ)) := by
  simp only [solution,pairMap,LinearMap.coe_mk,AddHom.coe_mk,FormalLog.ofCoefficients,
    logarithmicSolution,map_add,map_mul,turn_embed,turn_logarithm]
  ring

theorem first_variation_ne_zero : turn solution-solution ≠ 0 := by
  rw [first_variation]
  apply (map_ne_zero_iff _ embed_injective).mpr
  intro hh
  have h := congrArg (PowerSeries.coeff 1) hh
  simp at h

theorem second_variation : turn (turn solution-solution)-(turn solution-solution) = 0 := by
  rw [first_variation,turn_embed,sub_self]

private def coefficientRealization :
    ((ℕ → ℂ) × (ℕ → ℂ)) →ₗ[ℂ] FormalLog.Pair ℂ where
  toFun := FormalLog.ofCoefficients
  map_add' p q := by apply Prod.ext <;> ext n <;> simp [FormalLog.ofCoefficients]
  map_smul' c p := by apply Prod.ext <;> ext n <;> simp [FormalLog.ofCoefficients]

private theorem coefficientRealization_injective : Function.Injective coefficientRealization :=
  Function.LeftInverse.injective FormalLog.coefficients_ofCoefficients

/-- All four independently constructed solutions, embedded in the logarithmic
differential field. -/
def realization :
    (solutionSpace : Submodule ℂ ((ℕ → ℂ) × (ℕ → ℂ))) →ₗ[ℂ] Field :=
  pairMap.comp (coefficientRealization.comp solutionSpace.subtype)

theorem realization_injective : Function.Injective realization :=
  pairMap_injective.comp (coefficientRealization_injective.comp Subtype.val_injective)

def fieldSpace : Submodule ℂ Field := LinearMap.range realization

theorem fieldSpace_finrank : Module.finrank ℂ fieldSpace = 4 := by
  rw [fieldSpace,LinearMap.finrank_range_of_inj realization_injective]
  exact solutionSpace_finrank

theorem realization_equation
    (p : (solutionSpace : Submodule ℂ ((ℕ → ℂ) × (ℕ → ℂ)))) :
    equation (realization p) = 0 := by
  change equation (pairMap (FormalLog.ofCoefficients p.val)) = 0
  rw [equation_pairMap]
  have hh : FormalLog.operator localCoefficients (FormalLog.ofCoefficients p.val) = 0 := by
    apply FormalLog.coefficients_injective
    rw [operator_coefficients,FormalLog.coefficients_ofCoefficients]
    exact p.property
  rw [hh,map_zero]

theorem realization_ordinary_equation
    (p : (solutionSpace : Submodule ℂ ((ℕ → ℂ) × (ℕ → ℂ)))) :
    ordinaryEquation (realization p) = 0 := by
  have hh := realization_equation p
  rw [equation_normalization] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ x_ne_zero))

/-- Monodromy minus the identity on the four-dimensional realized space. -/
def fieldVariation :
    (solutionSpace : Submodule ℂ ((ℕ → ℂ) × (ℕ → ℂ))) →ₗ[ℂ] Field :=
  ((turn.restrictScalars ℂ).toLinearMap-LinearMap.id).comp realization

theorem fieldVariation_formula
    (p : (solutionSpace : Submodule ℂ ((ℕ → ℂ) × (ℕ → ℂ)))) :
    fieldVariation p = p.val.2 1 • embed (PowerSeries.mk (logCoefficient : ℕ → ℂ)) := by
  have hv := logarithmic_coefficient_classification p.property
  have hs : PowerSeries.mk p.val.2 = p.val.2 1 • PowerSeries.mk (logCoefficient : ℕ → ℂ) := by
    ext n
    simpa only [PowerSeries.coeff_mk,PowerSeries.coeff_smul,Pi.smul_apply] using congrFun hv n
  change turn (pairMap (FormalLog.ofCoefficients p.val))-
    pairMap (FormalLog.ofCoefficients p.val) = _
  have ht : turn (pairMap (FormalLog.ofCoefficients p.val))-
      pairMap (FormalLog.ofCoefficients p.val) = embed (PowerSeries.mk p.val.2) := by
    simp only [pairMap,LinearMap.coe_mk,AddHom.coe_mk,FormalLog.ofCoefficients,
      map_add,map_mul,turn_embed,turn_logarithm]
    ring
  rw [ht,hs,embed_smul]

theorem fieldVariation_range : LinearMap.range fieldVariation =
    Submodule.span ℂ {embed (PowerSeries.mk (logCoefficient : ℕ → ℂ))} := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨p.val.2 1,(fieldVariation_formula p).symm⟩
  · intro hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c • ⟨logarithmicSolution,logarithmicSolution_satisfies⟩,?_⟩
    rw [map_smul,fieldVariation_formula]
    simp [logarithmicSolution]

/-- Exact rank one in the actual differential field, on four independent
solutions of the certified original ordinary equation. -/
theorem fieldVariation_rank : Module.finrank ℂ (LinearMap.range fieldVariation) = 1 := by
  rw [fieldVariation_range]
  apply finrank_span_singleton
  simpa only [← first_variation] using first_variation_ne_zero

end
end BinomialPowerSums.FifthLocal.ConifoldField
