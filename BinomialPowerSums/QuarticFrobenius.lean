import BinomialPowerSums.QuarticJetEuler
import BinomialPowerSums.FormalLogExtension

/-! # Formal Frobenius solutions of the ordinary quartic equation

The indicial polynomial is the cube of the Euler operator. Its
inhomogeneous equation is solvable, with prescribed zero constant term,
for every forcing series with zero constant term. Applying this twice
constructs a solution whose leading logarithmic coefficient is the actual
ordinary quartic seed.
-/

namespace BinomialPowerSums.QuarticJet.Frobenius
open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def theta (s : ℂ⟦X⟧) : ℂ⟦X⟧ := X * derivative ℂ s

theorem coeff_theta (n : ℕ) (s : ℂ⟦X⟧) : coeff n (theta s) = n * coeff n s := by
  cases n with
  | zero => simp [theta]
  | succ n => simp [theta,coeff_derivative,mul_comm]

def equation (s : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  theta (theta (theta s)) -
    X * (C 12*theta (theta (theta s)) + C 18*theta (theta s) + C 10*theta s + C 2*s) -
    X * (X * (C 64*theta (theta (theta s)) + C 192*theta (theta s) + C 188*theta s + C 60*s))

def firstPart (s : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C 3*theta (theta s) - X*(C 36*theta (theta s) + C 36*theta s + C 10*s) -
    X*(X*(C 192*theta (theta s) + C 384*theta s + C 188*s))

def secondPart (s : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C 6*theta s - X*(C 72*theta s + C 36*s) - X*(X*(C 384*theta s + C 384*s))

@[simp] theorem constant_theta (s : ℂ⟦X⟧) : constantCoeff (theta s) = 0 := by
  simp [theta]

@[simp] theorem constant_firstPart (s : ℂ⟦X⟧) : constantCoeff (firstPart s) = 0 := by
  simp [firstPart]

@[simp] theorem constant_secondPart (s : ℂ⟦X⟧) : constantCoeff (secondPart s) = 0 := by
  simp [secondPart]

theorem equation_emb (s : ℂ⟦X⟧) : op (emb s) = emb (equation s) := by
  rw [op,δ_u,δ_w]
  simp only [δ_emb]
  simp only [equation,theta,p,u,w,x,map_sub,map_add,map_mul,map_ofNat]
  ring

theorem seed_equation : equation f₀ = 0 := by
  apply emb_injective
  rw [← equation_emb,emb_f,seed_ode,map_zero]

private def A (n : ℕ) : ℂ := 12*n^3 + 18*n^2 + 10*n + 2
private def B (n : ℕ) : ℂ := 64*n^3 + 192*n^2 + 188*n + 60

private noncomputable def solvePair (s : ℂ⟦X⟧) : ℕ → ℂ × ℂ
  | 0 => (0,coeff 1 s)
  | n+1 => ((solvePair s n).2,
      (coeff (n+2) s + A (n+1)*(solvePair s n).2 + B n*(solvePair s n).1) /
        ((n : ℂ)+2)^3)

private def solveCoeff (s : ℂ⟦X⟧) (n : ℕ) : ℂ := (solvePair s n).1

private theorem solveCoeff_zero (s : ℂ⟦X⟧) : solveCoeff s 0 = 0 := rfl
private theorem solveCoeff_one (s : ℂ⟦X⟧) : solveCoeff s 1 = coeff 1 s := rfl
private theorem solveCoeff_step (s : ℂ⟦X⟧) (n : ℕ) :
    solveCoeff s (n+2) =
      (coeff (n+2) s + A (n+1)*solveCoeff s (n+1) + B n*solveCoeff s n) /
        ((n : ℂ)+2)^3 := rfl

/-- A solution with zero constant coefficient, obtained by the exact
triangular recurrence whose leading term at index `n` is `n³`. -/
def solve (s : ℂ⟦X⟧) : ℂ⟦X⟧ := mk (solveCoeff s)

@[simp] theorem constant_solve (s : ℂ⟦X⟧) : constantCoeff (solve s) = 0 := rfl

theorem solve_equation (s : ℂ⟦X⟧) (hs : constantCoeff s = 0) :
    equation (solve s) = s := by
  ext n
  match n with
  | 0 => simpa [equation,coeff_zero_eq_constantCoeff_apply] using hs.symm
  | 1 =>
    simp only [equation,map_sub,map_add,coeff_succ_X_mul,coeff_zero_X_mul,
      coeff_C_mul,coeff_theta,solve,coeff_mk,solveCoeff_zero,solveCoeff_one]
    norm_num
  | n+2 =>
    simp only [equation,map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_theta,
      solve,coeff_mk]
    rw [solveCoeff_step]
    have hn : (n : ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,A,B]
    field_simp [hn]
    ring

def logarithmicOne : ℂ⟦X⟧ := solve (-(C 2 * firstPart f₀))
def logarithmicZero : ℂ⟦X⟧ := solve (-(secondPart f₀ + firstPart logarithmicOne))

theorem logarithmicOne_equation : equation logarithmicOne = -(C 2 * firstPart f₀) :=
  solve_equation _ (by simp)

theorem logarithmicZero_equation :
    equation logarithmicZero = -(secondPart f₀ + firstPart logarithmicOne) :=
  solve_equation _ (by simp)

local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev LogField := FormalLog.Extension L
abbrev coefficient : L →+* LogField := algebraMap L LogField
def embed : ℂ⟦X⟧ →+* LogField := coefficient.comp emb
def logarithm : LogField := RatFunc.X
def logDerivative : Derivation ℤ LogField LogField := FormalLog.derivative L x⁻¹
def logEuler : Derivation ℤ LogField LogField := coefficient x • logDerivative

theorem logEuler_embed (s : ℂ⟦X⟧) : logEuler (embed s) = embed (theta s) := by
  rw [logEuler,Derivation.smul_apply,smul_eq_mul]
  change coefficient x * FormalLog.derivative L x⁻¹ (coefficient (emb s)) = _
  rw [FormalLog.derivative_coefficient]
  change coefficient x * coefficient (laurentD (emb s)) = _
  rw [← map_mul,deriv_emb]
  simp only [embed,RingHom.comp_apply,theta,x,map_mul]

theorem logEuler_logarithm : logEuler logarithm = 1 := by
  rw [logEuler,Derivation.smul_apply,smul_eq_mul]
  change coefficient x * FormalLog.derivative L x⁻¹ (RatFunc.X : LogField) = 1
  rw [FormalLog.derivative_log,← map_mul,mul_inv_cancel₀ x_ne,map_one]

def logEquation (y : LogField) : LogField :=
  logEuler (logEuler (logEuler y)) - coefficient x *
    (12*logEuler (logEuler (logEuler y)) + 18*logEuler (logEuler y) + 10*logEuler y + 2*y) -
    coefficient x * (coefficient x *
      (64*logEuler (logEuler (logEuler y)) + 192*logEuler (logEuler y) + 188*logEuler y + 60*y))

theorem logEquation_embed (s : ℂ⟦X⟧) : logEquation (embed s) = embed (equation s) := by
  simp only [logEquation,logEuler_embed,equation,map_sub,map_mul,map_add,map_ofNat]
  rfl

theorem logEquation_add (a b : LogField) :
    logEquation (a+b) = logEquation a + logEquation b := by
  simp only [logEquation,map_add]
  ring

theorem logEquation_mul_log (s : ℂ⟦X⟧) :
    logEquation (embed s * logarithm) =
      embed (equation s) * logarithm + embed (firstPart s) := by
  simp only [logEquation,Derivation.leibniz,map_add,logEuler_embed,logEuler_logarithm,
    smul_eq_mul,mul_one,
    equation,firstPart,map_sub,map_mul,
    map_ofNat]
  simp only [show embed X = coefficient x from rfl]
  ring

theorem logEquation_mul_log_sq (s : ℂ⟦X⟧) :
    logEquation (embed s * logarithm^2) = embed (equation s) * logarithm^2 +
      2*embed (firstPart s)*logarithm + embed (secondPart s) := by
  simp only [logEquation,Derivation.leibniz,Derivation.leibniz_pow,map_add,
    logEuler_embed,logEuler_logarithm,smul_eq_mul,mul_one,
    equation,firstPart,secondPart,map_sub,map_mul,map_ofNat]
  norm_num
  have htwo : logEuler (2 : LogField) = 0 := logEuler.map_natCast 2
  simp [logEuler_logarithm,htwo]
  simp only [show embed X = coefficient x from rfl]
  simp only [coefficient,RatFunc.algebraMap_eq_C]
  ring

/-- The actual quartic seed is the nonzero leading logarithmic coefficient. -/
def logarithmicSolution : LogField :=
  embed f₀ * logarithm^2 + embed logarithmicOne * logarithm + embed logarithmicZero

theorem logarithmicSolution_equation : logEquation logarithmicSolution = 0 := by
  rw [logarithmicSolution,logEquation_add,logEquation_add,logEquation_mul_log_sq,
    logEquation_mul_log,logEquation_embed,seed_equation,logarithmicOne_equation,
    logarithmicZero_equation]
  simp only [map_zero,zero_mul,zero_add,map_neg,map_mul,map_add,map_ofNat]
  ring

theorem leading_logarithmic_coefficient_ne_zero : embed f₀ ≠ 0 := by
  apply (map_ne_zero_iff _ coefficient.injective).mpr
  rw [emb_f]
  exact f_ne

end
end BinomialPowerSums.QuarticJet.Frobenius
