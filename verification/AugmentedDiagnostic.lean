import BinomialPowerSums.DifferentialGaloisExtension
import BinomialPowerSums.ThirdOrderConcomitant
import BinomialPowerSums.DifferentialAffineMatrix
import BinomialPowerSums.QuarticJetEuler
import BinomialPowerSums.QuarticOrthogonalForm
import BinomialPowerSums.QuarticJetField
import BinomialPowerSums.QuarticOrthogonalSolutions
import BinomialPowerSums.QuarticAtFifthConifoldModule
import BinomialPowerSums.FifthConifoldTranslations
import BinomialPowerSums.QuarticFifthJointComparison
import BinomialPowerSums.DifferentialFractionGeneration
import BinomialPowerSums.FifthFullGalois
import BinomialPowerSums.SymplecticTransvectionGeneration
import BinomialPowerSums.QuarticRepresentativeDerivativeFields
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import BinomialPowerSums.FifthDerivativeTranscendenceBasis

-- SOURCE: BinomialPowerSums/QuarticFifthRelativeCore.lean

/-!
# Generic differential algebra for relative solution fields

Restricted derivations commute with solution-ring inclusions. Complete
fundamental solution algebras are stable under differential automorphisms,
and differential embeddings of intermediate fields extend to generated
fundamental solution fields. These facts do not depend on a chosen exponent.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

/-- Restriction to a solution ring retains the ambient derivative after
coercion. Stating this generically keeps large concrete matrix proofs
opaque when comparing differential structures. -/
theorem solutionRing_derivative_coe
    {K S n : Type*} [Field K] [Field S] [Algebra K S]
    [Differential K] [Differential S] [DifferentialAlgebra K S]
    [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val) :
    letI := ringDifferential A Y hY
    ∀ x : solutionRing (K := K) Y, ((x′ : solutionRing (K := K) Y) : S) = (x : S)′ := by
  let := ringDifferential A Y hY
  intro x
  rfl

/-- An inclusion is differential when both derivatives are restrictions
of the same ambient derivative. The differential instances remain opaque. -/
theorem subalgebra_inclusion_differential
    {K S : Type*} [Field K] [Field S] [Algebra K S] [Differential S]
    (R T : Subalgebra K S) [Differential R] [Differential T]
    (hR : ∀ x : R, ((x′ : R) : S) = (x : S)′)
    (hT : ∀ x : T, ((x′ : T) : S) = (x : S)′)
    (h : R ≤ T) (x : R) :
    Subalgebra.inclusion h x′ = (Subalgebra.inclusion h x)′ := by
  apply Subtype.ext
  exact (hR x).trans (hT (Subalgebra.inclusion h x)).symm

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

theorem differential_solutionRing_map_eq
    {C K S n : Type*} [Field C] [Field K] [Field S]
    [Algebra C K] [Algebra K S] [Algebra C S] [IsScalarTower C K S]
    [Differential K] [Differential S] [DifferentialAlgebra K S]
    [Fintype n] [DecidableEq n]
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val)
    (σ : S ≃ₐ[K] S) (hσ : ∀ x, σ x′ = (σ x)′) :
    (solutionRing (K := K) Y).map σ.toAlgHom = solutionRing (K := K) Y := by
  let Z := mapUnit σ.toRingHom Y
  let M := Y⁻¹*Z
  have hZ : derivative Z.val = A.map (algebraMap K S)*Z.val := by
    rw [mapUnit_val,derivative_map σ.toRingHom (fun x => (hσ x).symm),hY]
    change σ.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact σ.commutes (A i j)
  have hM : derivative M.val = 0 := transition_horizontal Y Z _ hY hZ
  have hm : ∀ i, ∃ a : K, coordinates M i = algebraMap K S a := by
    intro i
    obtain ⟨c,he⟩ := hc (coordinates M i) (coordinates_horizontal M hM i)
    exact ⟨algebraMap C K c,he.trans (IsScalarTower.algebraMap_apply C K S c)⟩
  have hZM : Z = Y*M := by dsimp [M]; group
  rw [image_solutionRing]
  change solutionRing (K := K) Z = solutionRing (K := K) Y
  rw [hZM,solutionRing_mul_eq Y M hm]

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

variable {C K E S n : Type*} [Field C] [IsAlgClosed C] [Field K] [Field E] [Field S]
  [Algebra C K] [Algebra K E] [Algebra K S] [Algebra E S]
  [Algebra C S] [IsScalarTower C K S] [IsScalarTower K E S]
  [Differential K] [Differential E] [Differential S]
  [DifferentialAlgebra K S] [DifferentialAlgebra E S]
  [Fintype n] [DecidableEq n]

/-- An arbitrary differential embedding of an intermediate field into a
generated fundamental solution field extends to an automorphism of the
whole field. The image of the intermediate field need not be prescribed. -/
theorem exists_differential_embedding_extension
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (hc0 : ∀ c : C, (algebraMap C S c)′ = 0)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) = A.map (algebraMap K S)*Y)
    [IsFractionRing (solutionRing (K := K) Y) S]
    (g : E →ₐ[K] S) (hg : ∀ x : E, g x′ = (g x)′) :
    ∃ τ : S ≃ₐ[K] S, (∀ x : S, τ x′ = (τ x)′) ∧
      ∀ x : E, τ (algebraMap E S x) = g x := by
  let i : E →+* S := algebraMap E S
  let A' : Matrix n n E := A.map (algebraMap K E)
  have hY' : derivative (Y : Matrix n n S) = A'.map i * Y := by
    rw [hY]
    congr 1
    ext a b
    exact IsScalarTower.algebraMap_apply K E S (A a b)
  let R := solutionRing (K := E) Y
  let R₀ := solutionRing (K := K) Y
  let := ringDifferential A' Y hY'
  let := ringDifferential A Y hY
  have := ringDifferentialAlgebra A' Y hY'
  have := ringDifferentialAlgebra A Y hY
  have : DifferentialAlgebra R₀ S := ⟨fun _ => rfl⟩
  have hle : R₀ ≤ R.restrictScalars K := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact coordinate_mem_solutionRing Y a
  let j : R₀ →ₐ[K] R := Subalgebra.inclusion hle
  have hjd (a : R₀) : j a′ = (j a)′ := by apply Subtype.ext; rfl
  have hZ := ringMatrix_equation A' Y hY'
  have hgen := ringMatrix_generates (K := E) Y
  let Z := ringMatrix (K := E) Y
  have hYg : derivative (Y : Matrix n n S) = A'.map g * Y := by
    rw [hY]
    congr 1
    ext a b
    exact (g.commutes (A a b)).symm
  have hψ : ∃ ψ : R →ₐ[K] S, (∀ a : R, ψ a′ = (ψ a)′) ∧
      ∀ x : E, ψ (algebraMap E R x) = g x := by
    let : Algebra E S := g.toRingHom.toAlgebra
    have : DifferentialAlgebra E S := ⟨fun x => (hg x).symm⟩
    have : IsScalarTower K E S :=
      IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
    obtain ⟨ψ,hdψ,_⟩ := exists_differential_comparison hc hc0 A' Y Z hYg hZ hgen
    refine ⟨ψ.restrictScalars K,hdψ,?_⟩
    intro x
    exact ψ.commutes x
  obtain ⟨ψ,hdψ,hψE⟩ := hψ
  let ψ₀ : R₀ →ₐ[K] S := ψ.comp j
  have hdψ₀ (a : R₀) : ψ₀ a′ = (ψ₀ a)′ := by
    change ψ (j a′) = (ψ (j a))′
    rw [hjd,hdψ]
  obtain ⟨e,he,hde⟩ := differential_map_solutionRing_automorphism hc A Y hY ψ₀ hdψ₀
  let τ : S ≃ₐ[K] S := IsFractionRing.algEquivOfAlgEquiv e
  have hτ (a : R₀) : τ (a : S) = ψ (j a) :=
    (IsFractionRing.algEquivOfAlgEquiv_algebraMap e a).trans (he a)
  have hτR (x : R) : τ (x : S) = ψ x := by
    obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R₀ (x : S)
    have hb0 : (b : S) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hx : x * j b = j a := by
      apply Subtype.ext
      change (x : S)*(b : S) = a
      rw [← hab]
      exact div_mul_cancel₀ _ hb0
    have heq := congrArg ψ hx
    rw [map_mul,← hτ,← hτ] at heq
    have hbτ : τ (b : S) ≠ 0 := by
      intro h
      apply hb0
      exact τ.injective (h.trans (map_zero τ).symm)
    apply mul_right_cancel₀ hbτ
    rw [← map_mul,heq]
    exact congrArg τ (congrArg Subtype.val hx)
  refine ⟨τ,fun x => fraction_automorphism_differential e hde x,?_⟩
  intro x
  exact (hτR (algebraMap E R x)).trans (hψE x)

end
end BinomialPowerSums.DifferentialMatrix


-- SOURCE: BinomialPowerSums/ThirdOrderAffineContinuation.lean

/-!
# The affine companion system of a third-order equation

The last coordinate records the explicit inhomogeneous term.  These
identities allow an actual particular solution to be placed in the same
fundamental matrix as a homogeneous basis.
-/

namespace BinomialPowerSums.ThirdOrderAffine

open ThirdConcomitant DifferentialMatrix
open scoped Differential Matrix
noncomputable section

variable {F : Type*} [Field F]

def system (a : Fin 4 → F) : Matrix (Fin 3) (Fin 3) F :=
  ![![0, 1, 0], ![0, 0, 1], ![-a 0 / a 3, -a 1 / a 3, -a 2 / a 3]]

def forcing (a : Fin 4 → F) (b : F) : Fin 3 → F := ![0, 0, b / a 3]

theorem system_map {G : Type*} [Field G] (f : F →+* G) (a : Fin 4 → F) :
    (system a).map f = system (fun i => f (a i)) := by
  ext i j
  change f (system a i j) = system (fun k => f (a k)) i j
  fin_cases i <;> fin_cases j <;> simp [system]

variable [Differential F]

theorem jet_equation (a : Fin 4 → F) (ha : a 3 ≠ 0) (y b : F)
    (hy : equation a y = b) :
    (fun i => (jet y i)′) = system a *ᵥ jet y + forcing a b := by
  funext i
  fin_cases i
  · simp [system, forcing, jet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [system, forcing, jet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp only [equation] at hy
    simp [system, forcing, jet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    field_simp [ha]
    linear_combination hy

theorem homogeneous_jet_equation (a : Fin 4 → F) (ha : a 3 ≠ 0) (y : F)
    (hy : equation a y = 0) :
    (fun i => (jet y i)′) = system a *ᵥ jet y := by
  have hzero : forcing a (0 : F) = 0 := by
    funext i
    fin_cases i <;> simp [forcing]
  simpa only [hzero, add_zero] using jet_equation a ha y 0 hy

end
end BinomialPowerSums.ThirdOrderAffine


-- SOURCE: BinomialPowerSums/QuarticCompanionEquationContinuation.lean

/-!
# Explicit forcing for the actual ordinary quartic companions

The forcing term is a polynomial, with its coefficient fixed by the
first two values of the actual companion.  The ordinary-derivative
operator is identified with the existing Euler-derivative operator.
-/

namespace BinomialPowerSums.QuarticCompanionAffine

open PowerSeries PrimeJet CompanionJets Companions QuarticJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def discrepancy (i : ℕ) : ℚ :=
  ordinaryCompanion 4 i 1 - 2 * ordinaryCompanion 4 i 0

private def eulerSeries (s : ℂ⟦X⟧) := X * derivative ℂ s

private theorem coeff_eulerSeries (n : ℕ) (s : ℂ⟦X⟧) :
    coeff n (eulerSeries s) = n * coeff n s := by
  cases n with
  | zero => simp [eulerSeries]
  | succ n => simp [eulerSeries, coeff_derivative, mul_comm]

theorem companion_euler_equation (i : ℕ) (hi : i < 2) :
    op (series (ordinaryCompanion 4 i)) = emb (X * C (discrepancy i : ℂ)) := by
  let s : ℂ⟦X⟧ := mk fun n => (ordinaryCompanion 4 i n : ℂ)
  have h : eulerSeries (eulerSeries (eulerSeries s)) -
      X * (C 12 * eulerSeries (eulerSeries (eulerSeries s)) +
        C 18 * eulerSeries (eulerSeries s) + C 10 * eulerSeries s + C 2 * s) -
      X * (X * (C 64 * eulerSeries (eulerSeries (eulerSeries s)) +
        C 192 * eulerSeries (eulerSeries s) + C 188 * eulerSeries s + C 60 * s)) =
      X * C (discrepancy i : ℂ) := by
    ext n
    match n with
    | 0 => simp [eulerSeries]
    | 1 =>
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_C_mul,
        coeff_eulerSeries, coeff_zero_X_mul, s, coeff_mk]
      simp [discrepancy]
    | n + 2 =>
      have h' := congrArg (Rat.castHom ℂ) (recurrence i hi n)
      simp only [show ∀ a : ℚ, Rat.castHom ℂ a = (a : ℂ) from fun _ => rfl] at h'
      push_cast at h'
      simp only [map_sub, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_C,
        coeff_eulerSeries, s, coeff_mk, Nat.cast_succ, Nat.succ_ne_zero, if_false]
      linear_combination h'
  change op (emb s) = _
  rw [← h, op, δ_u, δ_w]
  simp only [δ_emb]
  simp only [eulerSeries, p, u, w, x, map_sub, map_add, map_mul, map_ofNat]
  ring

def forcingPolynomial (i : ℕ) : K :=
  ((Polynomial.X * Polynomial.C (discrepancy i : ℂ) : Polynomial ℂ) : RatFunc ℂ)

theorem operator_value (a : ℕ → ℚ) :
    (∑ i : Fin 4, inc (QuarticOrthogonal.coefficients (RatFunc.X : K) i) *
      jet a i.val) = op (series a) := by
  have h₁ (k : ℕ) : δ (jet a k) = x * jet a (k + 1) := by
    rw [δ, Derivation.smul_apply, smul_eq_mul, laurentD_jet]
  have h₂ : series a = jet a 0 := rfl
  have hx : inc (RatFunc.X : K) = x := inc_Xr
  symm
  rw [op, δ_u, δ_w, h₂, Fin.sum_univ_four]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h₁, δ_x]
  norm_num [QuarticOrthogonal.coefficients, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, map_mul, map_pow,
    map_ofNat, map_neg, map_add, map_sub, map_one, hx, p, u, w]
  ring

theorem companion_scalar_equation (i : ℕ) (hi : i < 2) :
    (∑ k : Fin 4, inc (QuarticOrthogonal.coefficients (RatFunc.X : K) k) *
      jet (ordinaryCompanion 4 i) k.val) = inc (forcingPolynomial i) := by
  rw [operator_value, companion_euler_equation i hi]
  change _ = (((Polynomial.X * Polynomial.C (discrepancy i : ℂ) : Polynomial ℂ) :
    RatFunc ℂ) : LaurentSeries ℂ)
  rw [← RatFunc.coe_coe, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
  rfl

end
end BinomialPowerSums.QuarticCompanionAffine


-- SOURCE: BinomialPowerSums/QuarticCompanionOriginContinuation.lean

/-!
# The actual augmented quartic system at the origin

The complete homogeneous quartic fundamental matrix and the first three
ordinary derivatives of the actual first companion form an invertible
rank-four fundamental matrix. Its fourth column has the explicit
polynomial forcing certified by the companion recurrence.
-/

namespace BinomialPowerSums.QuarticCompanionAffine

open ThirdConcomitant DifferentialMatrix FifthComplex
open scoped Differential Matrix RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] RelativePeriodAlgebra.rationalParameter
attribute [local instance] FifthComplex.rationalAlgebra FifthComplex.parameter
attribute [local instance] FifthComplex.rationalDifferentialAlgebra
attribute [local instance] FifthComplex.logarithmAlgebra FifthComplex.rationalLogarithmTower
attribute [local instance] FifthComplex.laurentLogarithmTower FifthComplex.logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance originCompanionLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance originCompanionLogDifferential : Differential E :=
  ⟨QuarticJet.Frobenius.logDerivative⟩
local instance originCompanionLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- Ordinary-derivative coefficients of the quartic seed operator. -/
def scalarCoefficients : Fin 4 → K := QuarticOrthogonal.coefficients RatFunc.X

/-- The homogeneous first-order system of the quartic scalar equation. -/
def systemMatrix : Matrix (Fin 3) (Fin 3) K := ThirdOrderAffine.system scalarCoefficients

/-- The forcing column of the actual first quartic companion. -/
def forcingColumn : Matrix (Fin 3) (Fin 1) K :=
  fun i _ => ThirdOrderAffine.forcing scalarCoefficients (forcingPolynomial 1) i

abbrev Index := Fin 3 ⊕ Fin 1

/-- The common rational rank-four system for the actual companion. -/
def augmentedMatrix : Matrix Index Index K :=
  Matrix.fromBlocks systemMatrix forcingColumn 0 0

theorem index_card : Fintype.card Index = 4 := by decide

theorem scalarCoefficients_rational (i : Fin 4) :
    scalarCoefficients i = algebraMap QK K (QuarticJet.Frobenius.rationalOperator i) := by
  have hx : algebraMap QK K (RatFunc.X : QK) = (RatFunc.X : K) := by
    change PrincipalAnnihilator.ofRational (algebraMap (Polynomial ℚ) QK Polynomial.X) = _
    rw [PrincipalAnnihilator.ofRational_poly]
    simp
  rw [QuarticOrthogonal.operator_as_values]
  fin_cases i <;> simp [scalarCoefficients, QuarticOrthogonal.coefficients, hx, map_ofNat]

theorem scalarCoefficients_leading_ne_zero : scalarCoefficients 3 ≠ 0 := by
  rw [scalarCoefficients_rational]
  exact (map_ne_zero_iff _ (algebraMap QK K).injective).mpr
    QuarticJet.Frobenius.rationalOperator_leading_ne_zero

theorem scalarCoefficients_origin :
    (fun i => algebraMap K E (scalarCoefficients i)) = QuarticOrthogonal.extendedOperator E := by
  funext i
  rw [scalarCoefficients_rational, ← IsScalarTower.algebraMap_apply QK K E]
  rfl

theorem systemMatrix_origin :
    systemMatrix.map (algebraMap K E) =
      ThirdOrderAffine.system (QuarticOrthogonal.extendedOperator E) := by
  rw [systemMatrix, ThirdOrderAffine.system_map, scalarCoefficients_origin]

/-- The complete actual homogeneous origin matrix, viewed as a unit. -/
def homogeneousOriginUnit : (Matrix (Fin 3) (Fin 3) E)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero QuarticSolutionField.ambientMatrix
    QuarticSolutionField.ambientMatrix_determinant_ne_zero

theorem homogeneousOrigin_equation :
    derivative (homogeneousOriginUnit : Matrix (Fin 3) (Fin 3) E) =
      systemMatrix.map (algebraMap K E) * homogeneousOriginUnit := by
  ext i j
  have hp : QuarticOrthogonal.extendedOperator E 3 ≠ 0 := by
    rw [← scalarCoefficients_origin]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      scalarCoefficients_leading_ne_zero
  have h := ThirdOrderAffine.homogeneous_jet_equation
    (QuarticOrthogonal.extendedOperator E) hp
    (QuarticOrthogonal.Solutions.originSolution j)
    (QuarticOrthogonal.Solutions.originSolution_equation j)
  change (QuarticSolutionField.ambientMatrix.col j i)′ =
    (systemMatrix.map (algebraMap K E) *ᵥ QuarticSolutionField.ambientMatrix.col j) i
  rw [QuarticOrthogonal.Solutions.ordinary_column_jet, systemMatrix_origin]
  exact congrFun h i

/-- Every actual companion derivative is embedded in the origin logarithm field. -/
def originCompanionJet (n : ℕ) : E :=
  QuarticJet.Frobenius.coefficient
    (CompanionJets.jet (Companions.ordinaryCompanion 4 1) n)

theorem originCompanionJet_derivative (n : ℕ) :
    (originCompanionJet n)′ = originCompanionJet (n+1) := by
  change QuarticJet.Frobenius.logDerivative
    (QuarticJet.Frobenius.coefficient
      (CompanionJets.jet (Companions.ordinaryCompanion 4 1) n)) = _
  rw [QuarticJet.Frobenius.logDerivative, FormalLog.derivative_coefficient]
  exact congrArg QuarticJet.Frobenius.coefficient
    (CompanionJets.laurentD_jet (Companions.ordinaryCompanion 4 1) n)

/-- The actual three-jet companion column, with no initial coefficient removed. -/
def originColumn : Matrix (Fin 3) (Fin 1) E := fun i _ => originCompanionJet i.val

theorem originColumn_jet (j : Fin 1) :
    (fun i => originColumn i j) = ThirdConcomitant.jet (originCompanionJet 0) := by
  funext i
  fin_cases i <;> simp [originColumn, ThirdConcomitant.jet, originCompanionJet_derivative]

theorem originCompanion_scalar_equation :
    ThirdConcomitant.equation (fun i => algebraMap K E (scalarCoefficients i))
      (originCompanionJet 0) = algebraMap K E (forcingPolynomial 1) := by
  have h := congrArg QuarticJet.Frobenius.coefficient
    (companion_scalar_equation 1 (by decide))
  have hc (a : K) : QuarticJet.Frobenius.coefficient (QuarticJet.inc a) =
      algebraMap K E a := rfl
  simp only [map_sum, map_mul, hc] at h
  change (∑ k : Fin 4, algebraMap K E (scalarCoefficients k) * originCompanionJet k.val) =
    algebraMap K E (forcingPolynomial 1) at h
  simpa [ThirdConcomitant.equation, originCompanionJet_derivative,
    Fin.sum_univ_four] using h

theorem originColumn_equation :
    (fun i j => (originColumn i j)′) =
      systemMatrix.map (algebraMap K E) * originColumn +
        forcingColumn.map (algebraMap K E) := by
  have hp : algebraMap K E (scalarCoefficients 3) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K E).injective).mpr scalarCoefficients_leading_ne_zero
  have h := ThirdOrderAffine.jet_equation
    (fun i => algebraMap K E (scalarCoefficients i)) hp
    (originCompanionJet 0) (algebraMap K E (forcingPolynomial 1))
    originCompanion_scalar_equation
  have hf (i : Fin 3) (j : Fin 1) :
      algebraMap K E (forcingColumn i j) =
        ThirdOrderAffine.forcing (fun k => algebraMap K E (scalarCoefficients k))
          (algebraMap K E (forcingPolynomial 1)) i := by
    fin_cases i <;> simp [forcingColumn, ThirdOrderAffine.forcing]
  ext i j
  change ((fun k => originColumn k j) i)′ =
    (systemMatrix.map (algebraMap K E) *ᵥ (fun k => originColumn k j)) i +
      algebraMap K E (forcingColumn i j)
  rw [originColumn_jet, systemMatrix, ThirdOrderAffine.system_map, hf]
  exact congrFun h i

/-- The full actual quartic system with the first companion adjoined. -/
def originUnit : (Matrix Index Index E)ˣ := affineUnit homogeneousOriginUnit originColumn

theorem origin_equation : derivative (originUnit : Matrix Index Index E) =
    augmentedMatrix.map (algebraMap K E) * originUnit :=
  affineUnit_equation systemMatrix forcingColumn homogeneousOriginUnit originColumn
    homogeneousOrigin_equation originColumn_equation

/-- The actual companion and every successive derivative already belong
to the generated differential solution ring. -/
theorem originCompanionJet_mem_solutionRing (n : ℕ) :
    originCompanionJet n ∈ solutionRing (K := K) originUnit := by
  induction n with
  | zero =>
    have h := coordinate_mem_solutionRing (K := K) originUnit
      (.inl (.inl (0 : Fin 3), .inr (0 : Fin 1)))
    change originCompanionJet (0 : Fin 3).val ∈ solutionRing (K := K) originUnit at h
    simpa using h
  | succ n ih =>
    rw [← originCompanionJet_derivative]
    exact derivative_mem_solutionRing augmentedMatrix originUnit origin_equation _ ih

/-- Its field is generated exactly by the homogeneous fundamental coordinates
and the three actual companion derivatives. -/
theorem origin_generated_field :
    IntermediateField.adjoin K (Set.range (coordinates originUnit)) =
      IntermediateField.adjoin K (Set.range (coordinates homogeneousOriginUnit)) ⊔
        IntermediateField.adjoin K
          (Set.range fun p : Fin 3 × Fin 1 => originCompanionJet p.1.val) :=
  affineUnit_generated_field homogeneousOriginUnit originColumn

end
end BinomialPowerSums.QuarticCompanionAffine


-- SOURCE: BinomialPowerSums/FifthConifoldOrdinaryPointContinuation.lean

/-!
# Ordinary-point fundamental matrices in the fifth conifold field

Every regular matrix system admits a log-free complete local system.
This construction allows arbitrary rank, in particular affine extensions
formed by adjoining particular companion solutions.
-/

namespace BinomialPowerSums.FifthConifoldOrdinaryPoint

open FifthLocal DifferentialMatrix
open scoped Differential PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev LocalField := ConifoldField.Field
local instance : Differential LocalField := ⟨ConifoldField.originalDerivative⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem derivative_embed (f : ℂ⟦X⟧) :
    (ConifoldField.embed f)′ = 32 * ConifoldField.embed (PowerSeries.derivative ℂ f) := by
  change ConifoldField.originalDerivative (ConifoldField.embed f) = _
  rw [ConifoldField.originalDerivative, Derivation.smul_apply, smul_eq_mul,
    ConifoldField.localDerivative_embed]

def fundamentalMatrix (A : Matrix n n ℂ⟦X⟧) : Matrix n n LocalField :=
  (OrdinaryPoint.fundamental A).map ConifoldField.embed

theorem fundamentalMatrix_isUnit (A : Matrix n n ℂ⟦X⟧) :
    IsUnit (fundamentalMatrix A) :=
  (OrdinaryPoint.fundamental_isUnit A).map ConifoldField.embed.mapMatrix

def fundamentalUnit (A : Matrix n n ℂ⟦X⟧) : (Matrix n n LocalField)ˣ :=
  (fundamentalMatrix_isUnit A).unit

@[simp] theorem fundamentalUnit_val (A : Matrix n n ℂ⟦X⟧) :
    (fundamentalUnit A : Matrix n n LocalField) = fundamentalMatrix A :=
  (fundamentalMatrix_isUnit A).unit_spec

theorem equation (A : Matrix n n ℂ⟦X⟧) :
    derivative (fundamentalMatrix A) =
      (32 : LocalField) • A.map ConifoldField.embed * fundamentalMatrix A := by
  have hd : derivative (fundamentalMatrix A) =
      (32 : LocalField) •
        Matrix.map (fun i j => PowerSeries.derivative ℂ (OrdinaryPoint.fundamental A i j))
          ConifoldField.embed := by
    ext i j
    exact derivative_embed _
  rw [hd, OrdinaryPoint.fundamental_equation]
  change (32 : LocalField) • ConifoldField.embed.mapMatrix
    (A * OrdinaryPoint.fundamental A) = _
  rw [map_mul, smul_mul_assoc]
  rfl

theorem fixed_by_coefficient_automorphism
    (σ : LocalField ≃+* LocalField)
    (hσ : ∀ a : ConifoldField.Laurent,
      σ (ConifoldField.coefficient a) = ConifoldField.coefficient a)
    (A : Matrix n n ℂ⟦X⟧) (i j : n) :
    σ (fundamentalMatrix A i j) = fundamentalMatrix A i j :=
  hσ (PrimeJet.emb (OrdinaryPoint.fundamental A i j))

end
end BinomialPowerSums.FifthConifoldOrdinaryPoint


-- SOURCE: BinomialPowerSums/QuarticCompanionConifoldContinuation.lean

/-!
# A complete augmented quartic system at the fifth-power conifold

The actual companion forcing is polynomial.  Therefore the augmented
rank-four system is ordinary at `z = 1/32`, just as its homogeneous
rank-three part is. Its complete local fundamental matrix is log-free
and fixed by every complex conifold translation.
-/

namespace BinomialPowerSums.QuarticCompanionAffine.Conifold

open RelativePeriodAlgebra FifthComplex FifthLocal DifferentialMatrix
open scoped Differential PowerSeries RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev LocalField := ConifoldField.Field
local instance : Differential LocalField := ⟨ConifoldField.originalDerivative⟩
local instance : CharZero LocalField :=
  charZero_of_injective_algebraMap (algebraMap ℂ LocalField).injective

theorem embed_C (c : ℂ) :
    ConifoldField.embed (PowerSeries.C c) = algebraMap ℂ LocalField c := by
  have he : PrimeJet.emb (PowerSeries.C c) = algebraMap ℂ ConifoldField.Laurent c := by
    rw [LaurentSeries.algebraMap_apply]
    exact PowerSeries.coe_C c
  change algebraMap ConifoldField.Laurent LocalField (PrimeJet.emb (PowerSeries.C c)) = _
  rw [he]
  exact (IsScalarTower.algebraMap_apply ℂ ConifoldField.Laurent LocalField c).symm

theorem parameter_map : algebraMap K LocalField (RatFunc.X : K) =
    ConifoldField.embed QuarticAtFifthConifold.parameterSeries := by
  have hx : algebraMap QK K (RatFunc.X : QK) = (RatFunc.X : K) := by
    change PrincipalAnnihilator.ofRational (algebraMap (Polynomial ℚ) QK Polynomial.X) = _
    rw [PrincipalAnnihilator.ofRational_poly]
    simp
  rw [← hx, ← IsScalarTower.algebraMap_apply QK K LocalField]
  change ConifoldField.coefficient (ConifoldModule.baseMap RatFunc.X) =
    ConifoldField.coefficient (PrimeJet.emb QuarticAtFifthConifold.parameterSeries)
  have h := congrArg ConifoldField.coefficient
    (ConifoldModule.baseMap_polynomial (Polynomial.X : Polynomial ℚ))
  simpa only [RatFunc.algebraMap_X, Polynomial.map_X, Polynomial.X_comp,
    QuarticAtFifthConifold.parameterSeries, Polynomial.coe_mul, Polynomial.coe_add,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one] using h

theorem coefficients_map (i : Fin 4) :
    algebraMap K LocalField (scalarCoefficients i) =
      ConifoldField.embed (QuarticAtFifthConifold.coefficients i) := by
  rw [scalarCoefficients_rational, ← IsScalarTower.algebraMap_apply QK K LocalField,
    QuarticAtFifthConifold.coefficients_embed]

def forcingSeries : ℂ⟦X⟧ :=
  QuarticAtFifthConifold.parameterSeries * PowerSeries.C (discrepancy 1 : ℂ)

theorem forcing_map : algebraMap K LocalField (forcingPolynomial 1) =
    ConifoldField.embed forcingSeries := by
  have he : forcingPolynomial 1 = (RatFunc.X : K) * algebraMap ℂ K (discrepancy 1 : ℂ) := by
    simp [forcingPolynomial, RatFunc.algebraMap_eq_C]
    exact mul_comm _ _
  rw [he, map_mul, parameter_map, ← IsScalarTower.algebraMap_apply ℂ K LocalField]
  simp only [forcingSeries, map_mul, embed_C]

theorem leading_embed_ne_zero :
    ConifoldField.embed (QuarticAtFifthConifold.coefficients 3) ≠ 0 := by
  rw [← coefficients_map]
  exact (map_ne_zero_iff _ (algebraMap K LocalField).injective).mpr
    scalarCoefficients_leading_ne_zero

theorem leading_inverse_map :
    ConifoldField.embed ((QuarticAtFifthConifold.coefficients 3)⁻¹) =
      (ConifoldField.embed (QuarticAtFifthConifold.coefficients 3))⁻¹ := by
  apply mul_left_cancel₀ leading_embed_ne_zero
  rw [mul_inv_cancel₀ leading_embed_ne_zero, ← map_mul,
    QuarticAtFifthConifold.leading_inverse, map_one]

def localForcing : Matrix (Fin 3) (Fin 1) ℂ⟦X⟧ := fun i _ =>
  ![0, 0, PowerSeries.C (1/32) * forcingSeries *
    (QuarticAtFifthConifold.coefficients 3)⁻¹] i

def localMatrix : Matrix Index Index ℂ⟦X⟧ :=
  Matrix.fromBlocks QuarticAtFifthConifold.localMatrix localForcing 0 0

theorem localMatrix_map :
    (32 : LocalField) • localMatrix.map ConifoldField.embed =
      augmentedMatrix.map (algebraMap K LocalField) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change 32 * ConifoldField.embed (QuarticAtFifthConifold.localMatrix i j) =
        algebraMap K LocalField (systemMatrix i j)
      fin_cases i <;> fin_cases j <;>
        simp [QuarticAtFifthConifold.localMatrix, systemMatrix, ThirdOrderAffine.system,
          map_mul, map_neg, map_inv₀, map_div₀, map_ofNat, embed_C, coefficients_map,
          leading_inverse_map] <;> field_simp [leading_embed_ne_zero]
    | inr j =>
      change 32 * ConifoldField.embed (localForcing i j) =
        algebraMap K LocalField (forcingColumn i j)
      fin_cases i <;>
        simp [localForcing, forcingColumn, ThirdOrderAffine.forcing, map_mul, map_div₀,
          map_ofNat, embed_C, coefficients_map, forcing_map, leading_inverse_map]
      field_simp [leading_embed_ne_zero]
  | inr i =>
    cases j <;> simp [localMatrix, augmentedMatrix, Matrix.map_apply, Matrix.smul_apply,
      Matrix.fromBlocks, smul_eq_mul]

def fundamentalUnit : (Matrix Index Index LocalField)ˣ :=
  FifthConifoldOrdinaryPoint.fundamentalUnit localMatrix

theorem equation : derivative (fundamentalUnit : Matrix Index Index LocalField) =
    augmentedMatrix.map (algebraMap K LocalField) * fundamentalUnit := by
  rw [fundamentalUnit, FifthConifoldOrdinaryPoint.fundamentalUnit_val,
    FifthConifoldOrdinaryPoint.equation, localMatrix_map]

theorem translation_fixed (t : ℂ) (i j : Index) :
    FifthConifoldTranslations.ambientTranslation t (fundamentalUnit.val i j) =
      fundamentalUnit.val i j := by
  rw [fundamentalUnit, FifthConifoldOrdinaryPoint.fundamentalUnit_val]
  exact FifthConifoldOrdinaryPoint.fixed_by_coefficient_automorphism
    (FifthConifoldTranslations.ambientTranslation t).toRingEquiv
    (FifthConifoldTranslations.ambientTranslation_coefficient t) localMatrix i j

end
end BinomialPowerSums.QuarticCompanionAffine.Conifold


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthJointContinuation.lean

/-!
# Comparing the actual augmented quartic and fifth systems simultaneously

The origin system includes the actual canonical quartic particular companion.
At the conifold we construct a normalized full basis of the same augmented
equation. The differential comparison uses their complete invertible
fundamental matrices, without assuming a comparison of individual columns.
-/

namespace BinomialPowerSums.QuarticCompanionFifthJoint

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev Index := QuarticCompanionAffine.Index ⊕ Fin 4

def systemMatrix : Matrix Index Index K :=
  Matrix.fromBlocks QuarticCompanionAffine.augmentedMatrix 0 0 FifthSolutionField.systemMatrix

namespace Origin

open QuarticFifthJoint.Origin
attribute [local instance] algebra constantAlgebra differential differentialAlgebra constantTower
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

def quarticUnit : (Matrix QuarticCompanionAffine.Index QuarticCompanionAffine.Index Ambient)ˣ :=
  mapUnit copy.toRingHom QuarticCompanionAffine.originUnit

theorem quartic_equation : derivative quarticUnit.val =
    QuarticCompanionAffine.augmentedMatrix.map (algebraMap K Ambient) * quarticUnit.val := by
  rw [quarticUnit, mapUnit_val, derivative_map copy.toRingHom copy_differential,
    QuarticCompanionAffine.origin_equation]
  change copy.toRingHom.mapMatrix (_ * _) = _
  rw [map_mul]
  congr 1

def fundamentalUnit : (Matrix Index Index Ambient)ˣ :=
  directSumUnit quarticUnit QuarticFifthJoint.Origin.fifthUnit

theorem equation : derivative fundamentalUnit.val =
    systemMatrix.map (algebraMap K Ambient) * fundamentalUnit.val :=
  directSumUnit_equation _ _ quarticUnit QuarticFifthJoint.Origin.fifthUnit
    quartic_equation QuarticFifthJoint.Origin.fifth_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

end Origin

namespace Conifold

attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

def fundamentalUnit : (Matrix Index Index ConifoldField.Field)ˣ :=
  directSumUnit QuarticCompanionAffine.Conifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit

theorem equation : derivative fundamentalUnit.val =
    systemMatrix.map (algebraMap K ConifoldField.Field) * fundamentalUnit.val :=
  directSumUnit_equation _ _ QuarticCompanionAffine.Conifold.fundamentalUnit
    FifthConifoldComplex.fundamentalUnit QuarticCompanionAffine.Conifold.equation
    FifthSolutionRingComparison.conifold_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

end Conifold

attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.constantAlgebra QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra QuarticFifthJoint.Origin.constantTower
attribute [local instance] Origin.ringDifferential Conifold.ringDifferential
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

theorem origin_conifold_differential_equivalence :
    ∃ e : Origin.Ring ≃ₐ[K] Conifold.Ring, ∀ x, e x′ = (e x)′ :=
  exists_solutionRing_equiv QuarticFifthJoint.Origin.constants
    QuarticFifthJoint.Origin.constant_derivative FifthConifoldComplex.constants
    FifthConifoldComplex.constant_derivative systemMatrix Origin.fundamentalUnit
    Conifold.fundamentalUnit Origin.equation Conifold.equation

attribute [local instance] DifferentialFraction.differential

theorem origin_conifold_fraction_equivalence :
    ∃ e : FractionRing Origin.Ring ≃ₐ[K] FractionRing Conifold.Ring,
      ∀ x, e x′ = (e x)′ := by
  obtain ⟨e,he⟩ := origin_conifold_differential_equivalence
  exact ⟨DifferentialFraction.equivalence e,
    DifferentialFraction.equivalence_differential e he⟩

end
end BinomialPowerSums.QuarticCompanionFifthJoint


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeField.lean

/-!
# The joint conifold field with its actual quartic and fifth factors

The two fundamental systems at the fifth conifold generate a differential
fraction field with complex constants.  The published fifth-power field
embeds through its proved conifold comparison.  Every fifth automorphism
extends to this actual joint field; no extension assumption is introduced.
-/



namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
set_option backward.isDefEq.respectTransparency false

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

abbrev Ring := QuarticCompanionFifthJoint.Conifold.Ring
abbrev Extension := FractionRing Ring

@[instance_reducible] def ringAlgebra : Algebra Ring Extension := OreLocalization.instAlgebra
@[instance_reducible] def baseAlgebra : Algebra K Extension :=
  OreLocalization.instAlgebra (R₀ := K) (R := Ring)

attribute [local instance] ringAlgebra baseAlgebra

theorem ringTower :
    @IsScalarTower K Ring Extension (inferInstance : Algebra K Ring).toSMul
      ringAlgebra.toSMul baseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] ringTower

theorem ringDifferentialAlgebra : DifferentialAlgebra K Ring :=
  DifferentialMatrix.ringDifferentialAlgebra QuarticCompanionFifthJoint.systemMatrix
    QuarticCompanionFifthJoint.Conifold.fundamentalUnit QuarticCompanionFifthJoint.Conifold.equation

attribute [local instance] ringDifferentialAlgebra
attribute [local instance] DifferentialFraction.differentialAlgebra

theorem differentialAlgebra : DifferentialAlgebra K Extension where
  deriv_algebraMap a := by
    change (algebraMap Ring Extension (algebraMap K Ring a))′ =
      algebraMap Ring Extension (algebraMap K Ring a′)
    rw [DifferentialFraction.derivative_algebraMap,deriv_algebraMap]

attribute [local instance] differentialAlgebra

@[instance_reducible] def constantAlgebra : Algebra ℂ Extension :=
  ((algebraMap K Extension).comp (algebraMap ℂ K)).toAlgebra

attribute [local instance] constantAlgebra

theorem constantTower :
    @IsScalarTower ℂ K Extension (inferInstance : Algebra ℂ K).toSMul
      baseAlgebra.toSMul constantAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] constantTower

/-- Faithful realization in the actual conifold logarithm field. -/
def ambientEmbedding : Extension →ₐ[K] ConifoldField.Field :=
  DifferentialFraction.embedding Ring.val Subtype.val_injective

theorem ambientEmbedding_differential (x : Extension) :
    ambientEmbedding x′ = (ambientEmbedding x)′ :=
  DifferentialFraction.embedding_differential Ring.val Subtype.val_injective (fun _ => rfl) x

theorem constants (x : Extension) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap ℂ Extension c := by
  have hd : (ambientEmbedding x)′ = 0 := by
    rw [← ambientEmbedding_differential,hx,map_zero]
  obtain ⟨c,hc⟩ := FifthConifoldComplex.constants (ambientEmbedding x) hd
  refine ⟨c,ambientEmbedding.injective ?_⟩
  change ambientEmbedding x = ambientEmbedding (algebraMap ℂ Extension c)
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,ambientEmbedding.commutes]
  exact hc.trans (IsScalarTower.algebraMap_apply ℂ K ConifoldField.Field c)

theorem constant_derivative (c : ℂ) : (algebraMap ℂ Extension c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,deriv_algebraMap,
    FifthSolutionField.base_constant_derivative,map_zero]

def fundamentalUnit : (Matrix QuarticCompanionFifthJoint.Index QuarticCompanionFifthJoint.Index Extension)ˣ :=
  mapUnit (algebraMap Ring Extension)
    (ringMatrix (K := K) QuarticCompanionFifthJoint.Conifold.fundamentalUnit)

local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction

set_option synthInstance.maxHeartbeats 100000 in
theorem fundamentalUnit_equation : derivative fundamentalUnit.val =
    QuarticCompanionFifthJoint.systemMatrix.map (algebraMap K Extension)*fundamentalUnit.val :=
  fraction_system_equation (K := K) (R := Ring) (F := Extension)
    (n := QuarticCompanionFifthJoint.Index) QuarticCompanionFifthJoint.systemMatrix
    (ringMatrix (K := K) QuarticCompanionFifthJoint.Conifold.fundamentalUnit)
    (ringMatrix_equation _ _ QuarticCompanionFifthJoint.Conifold.equation)

theorem fundamentalUnit_generates :
    IsFractionRing (solutionRing (K := K) fundamentalUnit) Extension :=
  isFractionRing_generated_system
    (ringMatrix (K := K) QuarticCompanionFifthJoint.Conifold.fundamentalUnit)
    (ringMatrix_generates QuarticCompanionFifthJoint.Conifold.fundamentalUnit)

attribute [local instance] fundamentalUnit_generates
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.conifoldDifferential

abbrev FifthRing := FifthSolutionRingComparison.ConifoldRing

local instance : Algebra FifthRing (FractionRing FifthRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthRing)

def fifthRingMap : FifthRing →ₐ[K] Ring :=
  Subalgebra.inclusion (solutionRing_directSum_right
    QuarticCompanionAffine.Conifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit)

theorem fifthRingMap_injective : Function.Injective fifthRingMap :=
  Subalgebra.inclusion_injective _

theorem fifthRingMap_differential (a : FifthRing) :
    fifthRingMap a′ = (fifthRingMap a)′ :=
  subalgebra_inclusion_differential FifthRing Ring
    (solutionRing_derivative_coe FifthSolutionField.systemMatrix
      FifthConifoldComplex.fundamentalUnit FifthSolutionRingComparison.conifold_equation)
    (solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
      QuarticCompanionFifthJoint.Conifold.fundamentalUnit QuarticCompanionFifthJoint.Conifold.equation)
    (solutionRing_directSum_right QuarticCompanionAffine.Conifold.fundamentalUnit
      FifthConifoldComplex.fundamentalUnit) a

def fifthToFraction : FifthRing →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K) (R := Ring)).comp fifthRingMap

theorem fifthToFraction_injective : Function.Injective fifthToFraction :=
  (IsFractionRing.injective Ring Extension).comp fifthRingMap_injective

theorem fifthToFraction_differential (a : FifthRing) :
    fifthToFraction a′ = (fifthToFraction a)′ := by
  change algebraMap Ring Extension (fifthRingMap a′) =
    (algebraMap Ring Extension (fifthRingMap a))′
  rw [DifferentialFraction.derivative_algebraMap,fifthRingMap_differential]

def fifthFractionMap : FractionRing FifthRing →ₐ[K] Extension :=
  DifferentialFraction.embedding fifthToFraction fifthToFraction_injective

theorem fifthFractionMap_differential (x : FractionRing FifthRing) :
    fifthFractionMap x′ = (fifthFractionMap x)′ :=
  DifferentialFraction.embedding_differential fifthToFraction fifthToFraction_injective
    fifthToFraction_differential x

/-- The published fifth-power solution field in the joint conifold field. -/
def fifthEmbedding : FifthSolutionField.Extension →ₐ[K] Extension :=
  fifthFractionMap.comp FifthConifoldTransport.comparison.symm.toAlgHom

theorem fifthEmbedding_differential (x : FifthSolutionField.Extension) :
    fifthEmbedding x′ = (fifthEmbedding x)′ := by
  have hs : FifthConifoldTransport.comparison.symm x′ =
      (FifthConifoldTransport.comparison.symm x)′ := by
    apply FifthConifoldTransport.comparison.injective
    simpa only [AlgEquiv.apply_symm_apply] using
      (FifthConifoldTransport.comparison_differential
        (FifthConifoldTransport.comparison.symm x)).symm
  change fifthFractionMap (FifthConifoldTransport.comparison.symm x′) =
    (fifthFractionMap (FifthConifoldTransport.comparison.symm x))′
  rw [hs,fifthFractionMap_differential]

@[instance_reducible] def fifthAlgebra : Algebra FifthSolutionField.Extension Extension :=
  fifthEmbedding.toRingHom.toAlgebra

attribute [local instance] fifthAlgebra

theorem fifthTower :
    @IsScalarTower K FifthSolutionField.Extension Extension
      FifthSolutionField.baseAlgebra.toSMul fifthAlgebra.toSMul baseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => (fifthEmbedding.commutes a).symm

theorem fifthDifferentialAlgebra : DifferentialAlgebra FifthSolutionField.Extension Extension :=
  ⟨fun x => (fifthEmbedding_differential x).symm⟩

attribute [local instance] fifthTower fifthDifferentialAlgebra

theorem exists_fifth_extension (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, (∀ x, τ x′ = (τ x)′) ∧
      ∀ x, τ (fifthEmbedding x) = fifthEmbedding (σ.val x) := by
  obtain ⟨τ,hτ,hσ⟩ := exists_differential_automorphism_extension
    (C := ℂ) (K := K) (E := FifthSolutionField.Extension) (S := Extension)
    constants constant_derivative QuarticCompanionFifthJoint.systemMatrix fundamentalUnit
    fundamentalUnit_equation σ.val (fun x => (σ.property x).symm)
  exact ⟨τ,hτ,hσ⟩

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeStabilizer.lean

/-!
# The normal subgroup fixing the actual quartic solution factor

Differential automorphisms preserve the algebra generated by any complete
fundamental matrix. Conjugating a lift which fixes the quartic factor by
an arbitrary joint differential automorphism still fixes that factor.
-/



namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

abbrev QuarticRing := solutionRing (K := K) QuarticCompanionAffine.Conifold.fundamentalUnit

theorem quarticOriginal_equation :
    derivative QuarticCompanionAffine.Conifold.fundamentalUnit.val =
      QuarticCompanionAffine.augmentedMatrix.map (algebraMap K ConifoldField.Field) *
        QuarticCompanionAffine.Conifold.fundamentalUnit.val :=
  QuarticCompanionAffine.Conifold.equation

@[instance_reducible] def quarticRingDifferential : Differential QuarticRing :=
  DifferentialMatrix.ringDifferential QuarticCompanionAffine.augmentedMatrix
    QuarticCompanionAffine.Conifold.fundamentalUnit quarticOriginal_equation

attribute [local instance] quarticRingDifferential

def quarticRingMap : QuarticRing →ₐ[K] Ring :=
  Subalgebra.inclusion (solutionRing_directSum_left
    QuarticCompanionAffine.Conifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit)

theorem quarticRingMap_differential (x : QuarticRing) :
    quarticRingMap x′ = (quarticRingMap x)′ :=
  subalgebra_inclusion_differential QuarticRing Ring
    (solutionRing_derivative_coe QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionAffine.Conifold.fundamentalUnit quarticOriginal_equation)
    (solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
      QuarticCompanionFifthJoint.Conifold.fundamentalUnit QuarticCompanionFifthJoint.Conifold.equation)
    (solutionRing_directSum_left QuarticCompanionAffine.Conifold.fundamentalUnit
      FifthConifoldComplex.fundamentalUnit) x

def quarticToFraction : QuarticRing →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K) (R := Ring)).comp quarticRingMap

theorem quarticToFraction_differential (x : QuarticRing) :
    quarticToFraction x′ = (quarticToFraction x)′ := by
  change algebraMap Ring Extension (quarticRingMap x′) =
    (algebraMap Ring Extension (quarticRingMap x))′
  rw [DifferentialFraction.derivative_algebraMap,quarticRingMap_differential]

def quarticUnit : (Matrix QuarticCompanionAffine.Index QuarticCompanionAffine.Index Extension)ˣ :=
  mapUnit quarticToFraction.toRingHom (ringMatrix (K := K) QuarticCompanionAffine.Conifold.fundamentalUnit)

theorem quarticUnit_equation : derivative quarticUnit.val =
    QuarticCompanionAffine.augmentedMatrix.map (algebraMap K Extension)*quarticUnit.val := by
  rw [quarticUnit,mapUnit_val,
    derivative_map quarticToFraction.toRingHom (fun x => (quarticToFraction_differential x).symm),
    ringMatrix_equation QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionAffine.Conifold.fundamentalUnit quarticOriginal_equation]
  change quarticToFraction.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1

/-- The complete augmented quartic solution algebra in the joint field. -/
def quarticAlgebra : Subalgebra K Extension := solutionRing (K := K) quarticUnit

/-- The complete augmented quartic solution field in the joint field. -/
def quarticField : IntermediateField K Extension :=
  IntermediateField.adjoin K (Set.range (coordinates quarticUnit))

def IsDifferential (τ : Extension ≃ₐ[K] Extension) : Prop :=
  ∀ x, τ x′ = (τ x)′

def FixesQuartic (τ : Extension ≃ₐ[K] Extension) : Prop :=
  ∀ x ∈ quarticAlgebra, τ x = x

def Intertwines (τ : Extension ≃ₐ[K] Extension) (σ : FifthSolutionField.Automorphism) : Prop :=
  ∀ x, τ (fifthEmbedding x) = fifthEmbedding (σ.val x)

theorem differential_mul {τ υ : Extension ≃ₐ[K] Extension}
    (hτ : IsDifferential τ) (hυ : IsDifferential υ) : IsDifferential (τ*υ) := by
  intro x
  change τ (υ x′) = (τ (υ x))′
  rw [hυ,hτ]

theorem differential_inv {τ : Extension ≃ₐ[K] Extension}
    (hτ : IsDifferential τ) : IsDifferential τ⁻¹ := by
  intro x
  have h := congrArg τ.symm (hτ (τ.symm x))
  simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm

theorem intertwines_mul {τ υ : Extension ≃ₐ[K] Extension}
    {σ ρ : FifthSolutionField.Automorphism}
    (hτ : Intertwines τ σ) (hυ : Intertwines υ ρ) : Intertwines (τ*υ) (σ*ρ) := by
  intro x
  change τ (υ (fifthEmbedding x)) = fifthEmbedding (σ.val (ρ.val x))
  rw [hυ,hτ]

theorem intertwines_inv {τ : Extension ≃ₐ[K] Extension}
    {σ : FifthSolutionField.Automorphism} (hτ : Intertwines τ σ) :
    Intertwines τ⁻¹ σ⁻¹ := by
  intro x
  apply τ.injective
  change τ (τ.symm (fifthEmbedding x)) = τ (fifthEmbedding (σ.val.symm x))
  rw [τ.apply_symm_apply,hτ,σ.val.apply_symm_apply]

theorem quartic_stable (τ : Extension ≃ₐ[K] Extension) (hτ : IsDifferential τ)
    (x : Extension) (hx : x ∈ quarticAlgebra) : τ x ∈ quarticAlgebra := by
  have he := differential_solutionRing_map_eq constants QuarticCompanionAffine.augmentedMatrix
    quarticUnit quarticUnit_equation τ hτ
  have hm : τ x ∈ (solutionRing (K := K) quarticUnit).map τ.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨x,hx,rfl⟩
  rwa [he] at hm

theorem fixesQuartic_field {τ : Extension ≃ₐ[K] Extension} (hτ : FixesQuartic τ)
    (x : Extension) (hx : x ∈ quarticField) : τ x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hτ x (Algebra.subset_adjoin hx)
  | algebraMap a => exact τ.commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]

/-- Fifth automorphisms with an actual lift fixing the complete quartic factor. -/
def supported : Subgroup FifthSolutionField.Automorphism where
  carrier := {σ | ∃ τ : Extension ≃ₐ[K] Extension,
    IsDifferential τ ∧ FixesQuartic τ ∧ Intertwines τ σ}
  one_mem' := ⟨1,(fun _ => rfl),(fun _ _ => rfl),(fun _ => rfl)⟩
  mul_mem' := by
    rintro σ ρ ⟨τ,hτ,hqτ,heτ⟩ ⟨υ,hυ,hqυ,heυ⟩
    refine ⟨τ*υ,differential_mul hτ hυ,?_,intertwines_mul heτ heυ⟩
    intro x hx
    change τ (υ x) = x
    rw [hqυ x hx,hqτ x hx]
  inv_mem' := by
    rintro σ ⟨τ,hτ,hqτ,heτ⟩
    refine ⟨τ⁻¹,differential_inv hτ,?_,intertwines_inv heτ⟩
    intro x hx
    exact (congrArg τ.symm (hqτ x hx)).symm.trans (τ.symm_apply_apply x)

/-- Conjugation by an arbitrary fifth automorphism preserves the actual
relative image, since its joint lift preserves the quartic solution algebra. -/
theorem supported_conjugate (σ ρ : FifthSolutionField.Automorphism)
    (hρ : ρ ∈ supported) : σ*ρ*σ⁻¹ ∈ supported := by
  obtain ⟨τ,hτ,hqτ,heτ⟩ := hρ
  obtain ⟨υ,hυ,heυ⟩ := exists_fifth_extension σ
  refine ⟨υ*τ*υ⁻¹,differential_mul (differential_mul hυ hτ) (differential_inv hυ),?_,
    intertwines_mul (intertwines_mul heυ heτ) (intertwines_inv heυ)⟩
  intro x hx
  change υ (τ (υ.symm x)) = x
  rw [hqτ (υ.symm x) (quartic_stable υ⁻¹ (differential_inv hυ) x hx),υ.apply_symm_apply]

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthTransportContinuation.lean

/-!
# Transporting the actual quartic companion factor

The joint differential comparison transports the complete augmented
quartic factor onto its conifold counterpart. The proof compares full
fundamental matrices by a constant transition matrix. It does not require
the comparison to preserve a chosen particular column.

In particular every derivative of the original canonical quartic companion
has an explicit image in the relative quartic base field.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {C K S n : Type*} [Field C] [Field K] [Field S]
  [Algebra C K] [Algebra K S] [Algebra C S] [IsScalarTower C K S]
  [Differential S] [Fintype n] [DecidableEq n]

/-- Complete fundamental matrices of the same equation generate the same
solution ring when all constants of the ambient field lie in the base. -/
theorem solutionRing_eq_of_same_system
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y Z : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S) * Y.val)
    (hZ : derivative Z.val = A.map (algebraMap K S) * Z.val) :
    solutionRing (K := K) Y = solutionRing (K := K) Z := by
  let M := Z⁻¹ * Y
  have hM : derivative M.val = 0 := transition_horizontal Z Y _ hZ hY
  have hm : ∀ i, ∃ a : K, coordinates M i = algebraMap K S a := by
    intro i
    obtain ⟨c,he⟩ := hc (coordinates M i) (coordinates_horizontal M hM i)
    exact ⟨algebraMap C K c, he.trans (IsScalarTower.algebraMap_apply C K S c)⟩
  have hYM : Y = Z * M := by dsimp [M]; group
  rw [hYM, solutionRing_mul_eq Z M hm]

/-- A differential map from a generated fundamental ring has as its
range the ring of any complete target system for the same equation. -/
theorem solutionRing_range_eq_of_same_system
    {R : Type*} [CommRing R] [Algebra K R] [Differential R]
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n R)ˣ) (Z : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K R) * Y.val)
    (hZ : derivative Z.val = A.map (algebraMap K S) * Z.val)
    (hgen : Algebra.adjoin K (Set.range (coordinates Y)) = ⊤)
    (f : R →ₐ[K] S) (hf : ∀ a, f a′ = (f a)′) :
    f.range = solutionRing (K := K) Z := by
  have hW : derivative (mapUnit f.toRingHom Y).val =
      A.map (algebraMap K S) * (mapUnit f.toRingHom Y).val := by
    rw [mapUnit_val, derivative_map f.toRingHom (fun a => (hf a).symm), hY]
    change f.toRingHom.mapMatrix (_ * _) = _
    rw [map_mul]
    congr 1
    ext i j
    exact f.commutes (A i j)
  calc
    f.range = (⊤ : Subalgebra K R).map f := (Algebra.map_top f).symm
    _ = (solutionRing (K := K) Y).map f := by rw [solutionRing, hgen]
    _ = solutionRing (K := K) (mapUnit f.toRingHom Y) := image_solutionRing f Y
    _ = solutionRing (K := K) Z := solutionRing_eq_of_same_system hc A _ Z hW hZ

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.QuarticCompanionFifthTransport

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

namespace Origin

open QuarticFifthJoint.Origin
attribute [local instance] algebra constantAlgebra differential differentialAlgebra constantTower
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev Ring := QuarticCompanionFifthJoint.Origin.Ring
abbrev QuarticRing := solutionRing (K := K) QuarticCompanionFifthJoint.Origin.quarticUnit

@[instance_reducible] def quarticDifferential : Differential QuarticRing :=
  DifferentialMatrix.ringDifferential QuarticCompanionAffine.augmentedMatrix
    QuarticCompanionFifthJoint.Origin.quarticUnit
    QuarticCompanionFifthJoint.Origin.quartic_equation

attribute [local instance] quarticDifferential

/-- The complete augmented origin factor is included in the joint ring. -/
def quarticInclusion : QuarticRing →ₐ[K] Ring :=
  Subalgebra.inclusion (solutionRing_directSum_left
    QuarticCompanionFifthJoint.Origin.quarticUnit QuarticFifthJoint.Origin.fifthUnit)

theorem quarticInclusion_injective : Function.Injective quarticInclusion :=
  Subalgebra.inclusion_injective _

theorem quarticInclusion_differential (a : QuarticRing) :
    quarticInclusion a′ = (quarticInclusion a)′ :=
  subalgebra_inclusion_differential QuarticRing Ring
    (solutionRing_derivative_coe QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionFifthJoint.Origin.quarticUnit
      QuarticCompanionFifthJoint.Origin.quartic_equation)
    (solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
      QuarticCompanionFifthJoint.Origin.fundamentalUnit
      QuarticCompanionFifthJoint.Origin.equation)
    (solutionRing_directSum_left
      QuarticCompanionFifthJoint.Origin.quarticUnit QuarticFifthJoint.Origin.fifthUnit) a

theorem actualJet_mem (n : ℕ) :
    copy (QuarticCompanionAffine.originCompanionJet n) ∈ QuarticRing := by
  have h : copy (QuarticCompanionAffine.originCompanionJet n) ∈
      (solutionRing (K := K) QuarticCompanionAffine.originUnit).map copy :=
    Subalgebra.mem_map.mpr ⟨QuarticCompanionAffine.originCompanionJet n,
      QuarticCompanionAffine.originCompanionJet_mem_solutionRing n, rfl⟩
  rw [image_solutionRing] at h
  exact h

/-- The original canonical companion derivative, as an element of its
complete augmented origin solution ring. -/
def actualJet (n : ℕ) : QuarticRing :=
  ⟨copy (QuarticCompanionAffine.originCompanionJet n), actualJet_mem n⟩

theorem actualJet_value (n : ℕ) :
    (actualJet n : Ambient) = copy (QuarticCompanionAffine.originCompanionJet n) := rfl

theorem actualJet_derivative (n : ℕ) : (actualJet n)′ = actualJet (n+1) := by
  apply Subtype.ext
  calc
    (((actualJet n)′ : QuarticRing) : Ambient) = ((actualJet n : QuarticRing) : Ambient)′ :=
      solutionRing_derivative_coe QuarticCompanionAffine.augmentedMatrix
        QuarticCompanionFifthJoint.Origin.quarticUnit
        QuarticCompanionFifthJoint.Origin.quartic_equation (actualJet n)
    _ = ((actualJet (n+1) : QuarticRing) : Ambient) := by
      rw [actualJet_value, actualJet_value, copy_differential,
        QuarticCompanionAffine.originCompanionJet_derivative]

/-- The same original derivative inside the complete joint origin ring. -/
def jointActualJet (n : ℕ) : Ring := quarticInclusion (actualJet n)

theorem jointActualJet_value (n : ℕ) :
    (jointActualJet n : Ambient) = copy (QuarticCompanionAffine.originCompanionJet n) := rfl

theorem jointActualJet_derivative (n : ℕ) :
    (jointActualJet n)′ = jointActualJet (n+1) := by
  rw [jointActualJet, ← quarticInclusion_differential, actualJet_derivative]
  rfl

end Origin

open QuarticCompanionFifthRelative
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] Origin.quarticDifferential
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] FifthLocal.ConifoldModule.baseAlgebra FifthLocal.ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower

local instance : Differential FifthLocal.ConifoldField.Field :=
  ⟨FifthLocal.ConifoldField.originalDerivative⟩

/-- A certified comparison of the full joint systems; no individual
column is required to be fixed by this choice. -/
def jointComparison : Origin.Ring ≃ₐ[K] QuarticCompanionFifthJoint.Conifold.Ring :=
  Classical.choose QuarticCompanionFifthJoint.origin_conifold_differential_equivalence

theorem jointComparison_differential (a : Origin.Ring) :
    jointComparison a′ = (jointComparison a)′ :=
  Classical.choose_spec QuarticCompanionFifthJoint.origin_conifold_differential_equivalence a

/-- The actual joint origin ring maps faithfully into the conifold fraction field. -/
def jointMap : Origin.Ring →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K)
    (R := QuarticCompanionFifthJoint.Conifold.Ring)).comp jointComparison.toAlgHom

theorem jointMap_injective : Function.Injective jointMap :=
  (IsFractionRing.injective QuarticCompanionFifthJoint.Conifold.Ring Extension).comp
    jointComparison.injective

theorem jointMap_differential (a : Origin.Ring) : jointMap a′ = (jointMap a)′ := by
  change algebraMap QuarticCompanionFifthJoint.Conifold.Ring Extension (jointComparison a′) =
    (algebraMap QuarticCompanionFifthJoint.Conifold.Ring Extension (jointComparison a))′
  rw [DifferentialFraction.derivative_algebraMap, jointComparison_differential]

/-- Restrict the joint comparison to the complete actual quartic factor. -/
def factorMap : Origin.QuarticRing →ₐ[K] Extension :=
  jointMap.comp Origin.quarticInclusion

set_option maxHeartbeats 800000 in
theorem factorMap_injective : Function.Injective factorMap := by
  intro a b h
  exact Origin.quarticInclusion_injective (jointMap_injective h)

theorem factorMap_differential (a : Origin.QuarticRing) :
    factorMap a′ = (factorMap a)′ := by
  change jointMap (Origin.quarticInclusion a′) = (jointMap (Origin.quarticInclusion a))′
  rw [Origin.quarticInclusion_differential, jointMap_differential]

/-- The comparison maps the full augmented origin factor onto the exact
quartic algebra used by the relative independence theorem. -/
theorem factorMap_range : factorMap.range = quarticAlgebra := by
  exact solutionRing_range_eq_of_same_system constants
    QuarticCompanionAffine.augmentedMatrix
    (ringMatrix (K := K) QuarticCompanionFifthJoint.Origin.quarticUnit) quarticUnit
    (ringMatrix_equation QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionFifthJoint.Origin.quarticUnit
      QuarticCompanionFifthJoint.Origin.quartic_equation)
    quarticUnit_equation
    (ringMatrix_generates QuarticCompanionFifthJoint.Origin.quarticUnit)
    factorMap factorMap_differential

theorem factorMap_mem_quarticField (a : Origin.QuarticRing) : factorMap a ∈ quarticField := by
  apply IntermediateField.algebra_adjoin_le_adjoin K _
  change factorMap a ∈ quarticAlgebra
  rw [← factorMap_range]
  exact factorMap.mem_range_self a

local instance : Algebra Origin.QuarticRing (FractionRing Origin.QuarticRing) :=
  OreLocalization.instAlgebra
local instance : Algebra K (FractionRing Origin.QuarticRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := Origin.QuarticRing)

/-- The induced faithful comparison of the complete augmented quartic fields. -/
def factorFractionMap : FractionRing Origin.QuarticRing →ₐ[K] Extension :=
  DifferentialFraction.embedding factorMap factorMap_injective

theorem factorFractionMap_algebraMap (a : Origin.QuarticRing) :
    factorFractionMap (algebraMap Origin.QuarticRing (FractionRing Origin.QuarticRing) a) =
      factorMap a := DifferentialFraction.embedding_algebraMap factorMap factorMap_injective a

theorem factorFractionMap_differential (a : FractionRing Origin.QuarticRing) :
    factorFractionMap a′ = (factorFractionMap a)′ :=
  DifferentialFraction.embedding_differential factorMap factorMap_injective
    factorMap_differential a

/-- The full field image, not just the displayed companion column, is
the complete augmented quartic field in the joint conifold model. -/
theorem factorFractionMap_fieldRange : factorFractionMap.fieldRange = quarticField := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change factorFractionMap a ∈ quarticField
    obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective Origin.QuarticRing a
    rw [map_div₀, factorFractionMap_algebraMap, factorFractionMap_algebraMap]
    exact quarticField.div_mem (factorMap_mem_quarticField u) (factorMap_mem_quarticField v)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hi : coordinates quarticUnit i ∈ factorMap.range := by
      rw [factorMap_range]
      exact coordinate_mem_solutionRing quarticUnit i
    obtain ⟨a,ha⟩ := hi
    exact ⟨algebraMap Origin.QuarticRing (FractionRing Origin.QuarticRing) a,
      (factorFractionMap_algebraMap a).trans ha⟩

/-- The image of the original canonical companion derivative under the
actual joint differential comparison. -/
def transportedCompanionJet (n : ℕ) : Extension := jointMap (Origin.jointActualJet n)

theorem transportedCompanionJet_eq_factorMap (n : ℕ) :
    transportedCompanionJet n = factorMap (Origin.actualJet n) := rfl

theorem transportedCompanionJet_mem_quarticAlgebra (n : ℕ) :
    transportedCompanionJet n ∈ quarticAlgebra := by
  rw [transportedCompanionJet_eq_factorMap, ← factorMap_range]
  exact factorMap.mem_range_self (Origin.actualJet n)

/-- Every original actual quartic companion derivative lies in the
precise base of the fifth relative transcendence-basis theorem. -/
theorem transportedCompanionJet_mem_quarticField (n : ℕ) :
    transportedCompanionJet n ∈ quarticField :=
  factorMap_mem_quarticField (Origin.actualJet n)

theorem transportedCompanionJet_derivative (n : ℕ) :
    (transportedCompanionJet n)′ = transportedCompanionJet (n+1) := by
  rw [transportedCompanionJet, ← jointMap_differential, Origin.jointActualJet_derivative]
  rfl

end
end BinomialPowerSums.QuarticCompanionFifthTransport


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeGroup.lean

/-!
# Conifold translations generate a normal relative fifth image

A subgroup of the actual fifth differential Galois group which is stable
under conjugation and contains the full complex conifold flow contains
every symplectic transvection and therefore the whole actual fifth group.
-/

namespace BinomialPowerSums.QuarticFifthRelative

open RelativePeriodAlgebra FifthComplex FifthConifoldCoordinates FifthTransvectionOrbit
  SymplecticTransvectionClosure
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- A conjugation-stable subgroup of the actual fifth Galois group is
the full group as soon as it contains all complex conifold translations.
This reusable form isolates the group argument from the other differential
factor in a concrete compositum. -/
theorem fifth_subgroup_eq_top_of_conifold_translations
    (H : Subgroup FifthSolutionField.Automorphism)
    (hconj : ∀ σ ρ : FifthSolutionField.Automorphism, ρ ∈ H → σ*ρ*σ⁻¹ ∈ H)
    (ht : ∀ t : ℂ, FifthConifoldTranslations.conifoldTranslation t ∈ H) : H = ⊤ := by
  let G : Subgroup (Vector ≃ₗ[ℂ] Vector) := H.map actionHom
  have hGconj (σ : FifthSolutionField.Automorphism)
      {e : Vector ≃ₗ[ℂ] Vector} (he : e ∈ G) :
      actionHom σ * e * (actionHom σ)⁻¹ ∈ G := by
    obtain ⟨ρ,hρ,rfl⟩ := he
    refine ⟨σ*ρ*σ⁻¹,hconj σ ρ hρ,?_⟩
    rw [map_mul,map_mul,map_inv]
  have haxis : Axis symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating G vanishingVector := by
    intro t
    refine ⟨FifthConifoldTranslations.conifoldTranslation (t/transvectionScale),ht _,?_⟩
    apply LinearEquiv.ext
    intro x
    change (FifthSolutionField.actionMatrix
      (FifthConifoldTranslations.conifoldTranslation (t/transvectionScale))).mulVec x = _
    rw [actionMatrix_transvection,div_mul_cancel₀ t transvectionScale_ne_zero]
  have hall (v : Vector) : Axis symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating G v := by
    by_cases hv : v = 0
    · rw [hv]
      exact zero_axis _ _ _
    obtain ⟨σ,hσ⟩ := full_nonzero_orbit_of_irreducible
      FifthSolutionField.representation_irreducible vanishingVector v vanishingVector_ne_zero hv
    have he : actionEquiv σ vanishingVector = v := hσ
    intro t
    rw [← he,← conjugate_transvection symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating (actionEquiv σ)
        (actionMatrix_preserves σ)]
    exact hGconj σ (haxis t)
  apply top_unique
  intro σ _
  have hm := SymplecticTransvectionGeneration.isometry_mem symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate G hall
    (actionEquiv σ) (actionMatrix_preserves σ)
  obtain ⟨ρ,hρ,he⟩ := hm
  have heq : ρ = σ := actionHom_injective he
  simpa only [heq, SetLike.mem_coe] using hρ

end
end BinomialPowerSums.QuarticFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeTranslations.lean

/-!
# Every conifold transvection parameter fixes the quartic factor

All complex logarithm translations restrict to the actual joint solution
ring.  Their fraction-field actions fix the complete quartic factor and
intertwine exactly with the published fifth conifold translations.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] quarticRingDifferential
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.conifoldDifferential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩
local instance : Algebra FifthRing (FractionRing FifthRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthRing)

private theorem exists_ringTranslation (t : ℂ) :
    ∃ e : Ring ≃ₐ[K] Ring,
      (∀ x, (e x : ConifoldField.Field) =
        FifthConifoldTranslations.ambientTranslation t x) ∧
      ∀ x, e x′ = (e x)′ := by
  exact differential_map_solutionRing_automorphism FifthConifoldComplex.constants
    QuarticCompanionFifthJoint.systemMatrix QuarticCompanionFifthJoint.Conifold.fundamentalUnit
    QuarticCompanionFifthJoint.Conifold.equation
    ((FifthConifoldTranslations.ambientTranslation t).toAlgHom.comp Ring.val)
    (fun x => (FifthConifoldTranslations.ambientTranslation_differential t x).symm)

def ringTranslation (t : ℂ) : Ring ≃ₐ[K] Ring := Classical.choose (exists_ringTranslation t)

theorem ringTranslation_coe (t : ℂ) (x : Ring) :
    (ringTranslation t x : ConifoldField.Field) =
      FifthConifoldTranslations.ambientTranslation t x :=
  (Classical.choose_spec (exists_ringTranslation t)).1 x

theorem ringTranslation_differential (t : ℂ) (x : Ring) :
    ringTranslation t x′ = (ringTranslation t x)′ :=
  (Classical.choose_spec (exists_ringTranslation t)).2 x

def translation (t : ℂ) : Extension ≃ₐ[K] Extension :=
  DifferentialFraction.equivalence (ringTranslation t)

theorem translation_differential (t : ℂ) : IsDifferential (translation t) :=
  DifferentialFraction.equivalence_differential _ (ringTranslation_differential t)

theorem ambientTranslation_quarticUnit (t : ℂ) :
    mapUnit (FifthConifoldTranslations.ambientTranslation t).toRingHom
      QuarticCompanionAffine.Conifold.fundamentalUnit =
        QuarticCompanionAffine.Conifold.fundamentalUnit := by
  apply Units.ext
  ext i j
  exact QuarticCompanionAffine.Conifold.translation_fixed t i j

theorem ambientTranslation_quarticRing (t : ℂ) (x : QuarticRing) :
    FifthConifoldTranslations.ambientTranslation t x = (x : ConifoldField.Field) := by
  have hall (a : ConifoldField.Field) (ha : a ∈ QuarticRing) :
      FifthConifoldTranslations.ambientTranslation t a = a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      calc
        FifthConifoldTranslations.ambientTranslation t
            (coordinates QuarticCompanionAffine.Conifold.fundamentalUnit i) =
            coordinates (mapUnit (FifthConifoldTranslations.ambientTranslation t).toRingHom
              QuarticCompanionAffine.Conifold.fundamentalUnit) i :=
          (coordinates_mapUnit (FifthConifoldTranslations.ambientTranslation t).toRingHom
            QuarticCompanionAffine.Conifold.fundamentalUnit i).symm
        _ = _ := by rw [ambientTranslation_quarticUnit]
    | algebraMap a => exact (FifthConifoldTranslations.ambientTranslation t).commutes a
    | add a b _ _ ha hb => rw [map_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,ha,hb]
  exact hall x x.property

theorem ringTranslation_quarticRingMap (t : ℂ) (x : QuarticRing) :
    ringTranslation t (quarticRingMap x) = quarticRingMap x := by
  apply Subtype.ext
  rw [ringTranslation_coe]
  exact ambientTranslation_quarticRing t x

theorem translation_quarticToFraction (t : ℂ) (x : QuarticRing) :
    translation t (quarticToFraction x) = quarticToFraction x := by
  change DifferentialFraction.equivalence (ringTranslation t)
    (algebraMap Ring Extension (quarticRingMap x)) =
      algebraMap Ring Extension (quarticRingMap x)
  rw [DifferentialFraction.equivalence_algebraMap,ringTranslation_quarticRingMap]

theorem translation_fixesQuartic (t : ℂ) : FixesQuartic (translation t) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [quarticUnit,coordinates_mapUnit]
    exact translation_quarticToFraction t _
  | algebraMap a => exact (translation t).commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]

theorem ringTranslation_fifthRingMap (t : ℂ) (x : FifthRing) :
    ringTranslation t (fifthRingMap x) =
      fifthRingMap (FifthConifoldTranslations.ringTranslation t x) := by
  apply Subtype.ext
  rw [ringTranslation_coe]
  rfl

theorem translation_fifthToFraction (t : ℂ) (x : FifthRing) :
    translation t (fifthToFraction x) =
      fifthToFraction (FifthConifoldTranslations.ringTranslation t x) := by
  change DifferentialFraction.equivalence (ringTranslation t)
    (algebraMap Ring Extension (fifthRingMap x)) =
      algebraMap Ring Extension (fifthRingMap (FifthConifoldTranslations.ringTranslation t x))
  rw [DifferentialFraction.equivalence_algebraMap,ringTranslation_fifthRingMap]

theorem translation_fifthFractionMap (t : ℂ) (x : FractionRing FifthRing) :
    translation t (fifthFractionMap x) =
      fifthFractionMap (FifthConifoldTranslations.fractionTranslation t x) := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective FifthRing x
  simp only [map_div₀,FifthConifoldTranslations.fractionTranslation,
    DifferentialFraction.equivalence_algebraMap,fifthFractionMap,
    DifferentialFraction.embedding_algebraMap,translation_fifthToFraction]

/-- The supported joint action induces exactly the actual fifth conifold flow. -/
theorem translation_intertwines (t : ℂ) :
    Intertwines (translation t) (FifthConifoldTranslations.conifoldTranslation t) := by
  intro x
  have he : FifthConifoldTransport.comparison.symm
      ((FifthConifoldTranslations.conifoldTranslation t).val x) =
        FifthConifoldTranslations.fractionTranslation t (FifthConifoldTransport.comparison.symm x) := by
    change FifthConifoldTransport.comparison.symm
      (FifthConifoldTransport.comparison
        (FifthConifoldTranslations.fractionTranslation t (FifthConifoldTransport.comparison.symm x))) = _
    rw [FifthConifoldTransport.comparison.symm_apply_apply]
  change translation t (fifthFractionMap (FifthConifoldTransport.comparison.symm x)) =
    fifthFractionMap (FifthConifoldTransport.comparison.symm
      ((FifthConifoldTranslations.conifoldTranslation t).val x))
  rw [he,translation_fifthFractionMap]

/-- Every complex conifold translation occurs in the actual relative image. -/
theorem conifoldTranslation_mem_supported (t : ℂ) :
    FifthConifoldTranslations.conifoldTranslation t ∈ supported :=
  ⟨translation t,translation_differential t,translation_fixesQuartic t,
    translation_intertwines t⟩

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeSymplectic.lean

/-!
# Full fifth symplectic action while fixing the quartic solution field

The actual relative image is stable under conjugation by the full fifth
group and contains its complete conifold transvection subgroup. Full
nonzero vector orbits carry this axis to every other axis. Elementary
symplectic transvection generation then supplies every fifth automorphism
with a joint lift fixing the complete augmented quartic solution field.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex FifthConifoldCoordinates FifthTransvectionOrbit
  SymplecticTransvectionClosure
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- The relative image is the whole actual fifth differential Galois group. -/
theorem every_fifth_supported (σ : FifthSolutionField.Automorphism) : σ ∈ supported := by
  rw [QuarticFifthRelative.fifth_subgroup_eq_top_of_conifold_translations supported
    supported_conjugate conifoldTranslation_mem_supported]
  exact Subgroup.mem_top σ

theorem supported_eq_top : supported = ⊤ := by
  apply top_unique
  intro σ _
  exact every_fifth_supported σ

/-- Every fifth automorphism has an actual joint differential lift fixing
the entire augmented quartic solution field pointwise. -/
theorem exists_supported_fifth_extension (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[FifthComplex.K] Extension,
      IsDifferential τ ∧
      (∀ x ∈ quarticField, τ x = x) ∧ Intertwines τ σ := by
  obtain ⟨τ,hτ,hq,he⟩ := every_fifth_supported σ
  exact ⟨τ,hτ,fun x hx => fixesQuartic_field hq x hx,he⟩

/-- Every isometry of the certified rank-four alternating form is
realized by a joint differential automorphism fixing the quartic field. -/
theorem full_relative_symplectic_image (e : Vector ≃ₗ[ℂ] Vector)
    (he : ∀ x y, symplecticForm (e x) (e y) = symplecticForm x y) :
    ∃ (σ : FifthSolutionField.Automorphism) (τ : Extension ≃ₐ[FifthComplex.K] Extension),
      (∀ i j, FifthSolutionField.actionMatrix σ i j = e (Pi.single j 1) i) ∧
      IsDifferential τ ∧ (∀ x ∈ quarticField, τ x = x) ∧ Intertwines τ σ := by
  obtain ⟨σ,hσ⟩ := FifthSolutionField.fullSymplecticImage e he
  obtain ⟨τ,hτ,hq,heτ⟩ := exists_supported_fifth_extension σ
  exact ⟨σ,τ,hσ,hτ,hq,heτ⟩

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeEmbedding.lean

/-!
# Relative action for every actual fifth-field embedding

The differential extension argument also applies to an arbitrary
differential embedding of an intermediate field. Therefore changing the
chosen comparison of the fifth solution field with the joint local field
does not change the full relative action fixing the quartic factor.
-/



namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] fifthAlgebra fifthTower fifthDifferentialAlgebra fundamentalUnit_generates
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- Every actual differential embedding of the fifth field into the joint
field is conjugate to the compatible conifold embedding. -/
theorem embedding_conjugate (f : FifthSolutionField.Extension →ₐ[K] Extension)
    (hf : ∀ x, f x′ = (f x)′) :
    ∃ ν : Extension ≃ₐ[K] Extension, IsDifferential ν ∧
      ∀ x, ν (fifthEmbedding x) = f x := by
  exact exists_differential_embedding_extension constants constant_derivative
    QuarticCompanionFifthJoint.systemMatrix fundamentalUnit fundamentalUnit_equation f hf

/-- The full supported fifth action is independent of the chosen actual
differential embedding into the joint field. -/
theorem exists_supported_extension_of_embedding
    (f : FifthSolutionField.Extension →ₐ[K] Extension)
    (hf : ∀ x, f x′ = (f x)′) (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, IsDifferential τ ∧
      (∀ x ∈ quarticField, τ x = x) ∧ ∀ x, τ (f x) = f (σ.val x) := by
  obtain ⟨ν,hν,heν⟩ := embedding_conjugate f hf
  obtain ⟨υ,hυ,hqυ,heυ⟩ := every_fifth_supported σ
  let τ := ν*υ*ν⁻¹
  have hτ : IsDifferential τ :=
    differential_mul (differential_mul hν hυ) (differential_inv hν)
  have hqτ : FixesQuartic τ := by
    intro x hx
    change ν (υ (ν.symm x)) = x
    rw [hqυ (ν.symm x) (quartic_stable ν⁻¹ (differential_inv hν) x hx),ν.apply_symm_apply]
  refine ⟨τ,hτ,fun x hx => fixesQuartic_field hqτ x hx,?_⟩
  intro x
  change ν (υ (ν.symm (f x))) = f (σ.val x)
  rw [← heν x,ν.symm_apply_apply,heυ,heν]

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeJets.lean

/-!
# Four fifth-power jets over the complete quartic solution field

The supported full symplectic action gives a full constant-vector orbit
over the actual quartic factor. Polynomial orbit separation proves four
algebraically independent seed jets over that entire field, rather than
only over the rational-function base.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

local instance : CommRing Ring := inferInstance
local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction
local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def quarticBaseEquiv (τ : Extension ≃ₐ[K] Extension)
    (hτ : ∀ x ∈ quarticField, τ x = x) : Extension ≃ₐ[quarticField] Extension :=
  { τ.toRingEquiv with commutes' := fun x => hτ x x.property }

theorem fifthEmbedding_constant (c : ℂ) :
    fifthEmbedding (algebraMap ℂ FifthSolutionField.Extension c) =
      algebraMap ℂ Extension c :=
  fifthEmbedding.commutes (algebraMap ℂ K c)

def fifthMatrix : Matrix (Fin 4) (Fin 4) Extension :=
  FifthSolutionField.fundamentalMatrix.map fifthEmbedding

theorem fifthMatrix_isUnit : IsUnit fifthMatrix :=
  (FifthSolutionField.fundamentalMatrix.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr FifthSolutionField.fundamentalMatrix_determinant_ne_zero)).map
    fifthEmbedding.mapMatrix

/-- Every nonzero rational-base scaling of a fundamental column remains
independent over the full quartic factor. -/
theorem scaled_column_independent_of_embedding
    (f : FifthSolutionField.Extension →ₐ[K] Extension) (hf : ∀ x, f x′ = (f x)′)
    (j : Fin 4) (a : K) (ha : a ≠ 0) :
    AlgebraicIndependent quarticField
      (fun i : Fin 4 => algebraMap K Extension a *
        f (FifthSolutionField.fundamentalMatrix i j)) := by
  let Y : Matrix (Fin 4) (Fin 4) Extension := FifthSolutionField.fundamentalMatrix.map f
  have hYunit : IsUnit Y :=
    (FifthSolutionField.fundamentalMatrix.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr FifthSolutionField.fundamentalMatrix_determinant_ne_zero)).map
      f.mapMatrix
  have hfC (c : ℂ) : f (algebraMap ℂ FifthSolutionField.Extension c) =
      algebraMap ℂ Extension c := f.commutes (algebraMap ℂ K c)
  let a' : Extension := algebraMap K Extension a
  have ha' : a' ≠ 0 := (map_ne_zero_iff _ (algebraMap K Extension).injective).mpr ha
  have hY : Function.Surjective Y.mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hYunit
  let M : Matrix (Fin 4) (Fin 4) Extension := fun i r => a' * Y i r
  let T := M.mulVecLin
  have hTi (y : Fin 4 → Extension) (i : Fin 4) :
      T y i = a' * Y.mulVecLin y i := by
    change (∑ r, (a' * Y i r) * y r) =
      a' * (∑ r, Y i r * y r)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact mul_assoc _ _ _
  have hT : Function.Surjective T := by
    intro x
    obtain ⟨y,hy⟩ := hY (fun i => a'⁻¹ * x i)
    refine ⟨y,?_⟩
    funext i
    rw [hTi,hy]
    exact mul_inv_cancel_left₀ ha' (x i)
  apply PolynomialOrbit.independent_of_constant_orbit (C := ℂ) T hT
  intro c hc
  obtain ⟨σ,hσ⟩ := FifthSolutionField.fullColumnOrbit j c hc
  obtain ⟨τ,hτ,hq,he⟩ := exists_supported_extension_of_embedding f hf σ
  refine ⟨quarticBaseEquiv τ hq,?_⟩
  funext i
  change τ (algebraMap K Extension a *
    f (FifthSolutionField.basisFunctional j (Pi.single i 1))) = _
  rw [map_mul,τ.commutes,he,FifthSolutionField.action_formula,map_sum,hTi]
  change a' * (∑ r, f (algebraMap ℂ FifthSolutionField.Extension
    (FifthSolutionField.actionMatrix σ r j) *
      FifthSolutionField.basisFunctional r (Pi.single i 1))) =
      a' * (∑ r, f (FifthSolutionField.fundamentalMatrix i r) *
        algebraMap ℂ Extension (c r))
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul,hfC,hσ]
  exact mul_comm _ _

theorem scaled_column_independent_over_quartic (j : Fin 4) (a : K) (ha : a ≠ 0) :
    AlgebraicIndependent quarticField
      (fun i : Fin 4 => algebraMap K Extension a * fifthMatrix i j) :=
  scaled_column_independent_of_embedding fifthEmbedding fifthEmbedding_differential j a ha

theorem column_independent_over_quartic (j : Fin 4) :
    AlgebraicIndependent quarticField (fun i : Fin 4 => fifthMatrix i j) := by
  simpa only [map_one,one_mul] using scaled_column_independent_over_quartic j 1 one_ne_zero

/-- The actual seed jets represented in the published homogeneous field. -/
def seedJet (i : Fin 4) : FifthSolutionField.Extension :=
  (1/6 : FifthSolutionField.Extension) * FifthSolutionField.fundamentalMatrix i 3

theorem seedJet_origin_value (i : Fin 4) :
    (seedJet i : E) = QuarticJet.Frobenius.coefficient (complexJet i.val) := by
  change (1/6 : E) * (FifthSolutionField.fundamentalMatrix i 3 : E) = _
  rw [FifthSolutionField.seed_column_value]
  norm_num [← mul_assoc]

/-- Four actual fifth seed jets are independent over the entire quartic
augmented solution field in the common differential field. -/
theorem four_seed_jets_of_embedding
    (f : FifthSolutionField.Extension →ₐ[K] Extension) (hf : ∀ x, f x′ = (f x)′) :
    AlgebraicIndependent quarticField (fun i : Fin 4 => f (seedJet i)) := by
  have h := scaled_column_independent_of_embedding f hf 3 (1/6 : K) (by norm_num)
  convert h using 1
  funext i
  change f ((1/6 : FifthSolutionField.Extension) *
    FifthSolutionField.fundamentalMatrix i 3) =
      algebraMap K Extension (1/6) * f (FifthSolutionField.fundamentalMatrix i 3)
  simp only [map_mul,map_div₀,map_one,map_ofNat]

theorem four_seed_jets_over_quartic :
    AlgebraicIndependent quarticField (fun i : Fin 4 => fifthEmbedding (seedJet i)) :=
  four_seed_jets_of_embedding fifthEmbedding fifthEmbedding_differential

def seedJetField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range (fun i : Fin 4 => fifthEmbedding (seedJet i)))

theorem seedJetField_trdeg : Algebra.trdeg quarticField seedJetField = 4 := by
  simpa only [seedJetField,Fintype.card_fin,Nat.cast_ofNat] using
    QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
      (fun i : Fin 4 => fifthEmbedding (seedJet i)) four_seed_jets_over_quartic

local instance : Algebra quarticField (FractionRing (MvPolynomial (Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField) (R := MvPolynomial (Fin 4) quarticField)

/-- The four seed coordinates give a rational relative field, with no
residual algebraic extension of the field they generate. -/
def seedJetRationalEquiv :
    FractionRing (MvPolynomial (Fin 4) quarticField) ≃ₐ[quarticField] seedJetField := by
  simpa only [seedJetField] using four_seed_jets_over_quartic.aevalEquivField

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthRelativeDerivativeField.lean

/-!
# Complete fifth derivative fields over the quartic solution field

The relative independence theorem extends from the initial four jets to
the full field of all derivatives. Every four consecutive derivatives
generate that field and give a transcendence basis and a rational-field
presentation over the complete augmented quartic solution field.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

local instance : CommRing Ring := inferInstance
local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction
local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Algebra K quarticField := quarticField.toSubalgebra.algebra
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def seedVector (n : ℕ) : FifthComplex.Module :=
  (connection.deriv^[n]) (Pi.single 0 1)

theorem seedVector_value (n : ℕ) : seedMap (seedVector n) = complexJet n := by
  induction n with
  | zero => exact seedMap_single 0
  | succ n ih =>
    rw [seedVector,Function.iterate_succ_apply',← seedMap_horizontal]
    change CompanionJets.laurentD (seedMap (seedVector n)) = complexJet (n+1)
    rw [ih,complexJet_succ]

def seedFunctional : FifthComplex.Module →ₗ[K] FifthSolutionField.Extension where
  toFun v := (1/6 : FifthSolutionField.Extension) * FifthSolutionField.basisFunctional 3 v
  map_add' v w := by rw [map_add,mul_add]
  map_smul' a v := by
    rw [(FifthSolutionField.basisFunctional 3).map_smul]
    simp only [RingHom.id_apply,Algebra.smul_def]
    ring

theorem seedFunctional_origin_value (v : FifthComplex.Module) :
    (seedFunctional v : E) = QuarticJet.Frobenius.coefficient (seedMap v) := by
  change (1/6 : E) * topFunctional v = _
  rw [topFunctional_value]
  norm_num [← mul_assoc]

/-- Every ordinary derivative of the actual fifth seed, inside its
published differential solution field. -/
def allSeedJet (n : ℕ) : FifthSolutionField.Extension := seedFunctional (seedVector n)

theorem allSeedJet_origin_value (n : ℕ) :
    (allSeedJet n : E) = QuarticJet.Frobenius.coefficient (complexJet n) := by
  rw [allSeedJet,seedFunctional_origin_value,seedVector_value]

theorem allSeedJet_succ (n : ℕ) : (allSeedJet n)′ = allSeedJet (n+1) := by
  apply Subtype.ext
  change QuarticJet.Frobenius.logDerivative (allSeedJet n : E) = (allSeedJet (n+1) : E)
  rw [allSeedJet_origin_value,allSeedJet_origin_value]
  exact (FormalLog.derivative_coefficient L QuarticJet.x⁻¹ (complexJet n)).trans
    (congrArg QuarticJet.Frobenius.coefficient (complexJet_succ n))

theorem allSeedJet_initial (i : Fin 4) : allSeedJet i.val = seedJet i := by
  apply Subtype.ext
  rw [allSeedJet_origin_value,seedJet_origin_value]

theorem embedded_allSeedJet_succ (n : ℕ) :
    (fifthEmbedding (allSeedJet n))′ = fifthEmbedding (allSeedJet (n+1)) := by
  rw [← fifthEmbedding_differential,allSeedJet_succ]

theorem seedVector_shifted_span (k : ℕ) :
    Submodule.span K (Set.range (fun i : Fin 4 => seedVector (k+i.val))) = ⊤ := by
  have hi : LinearIndependent K (fun i : Fin 4 => seedVector (k+i.val)) := by
    apply LinearIndependent.of_comp seedMap
    simpa only [Function.comp_def,seedVector_value] using shifted_derivatives_independent k
  apply hi.span_eq_top_of_card_eq_finrank
  rw [Fintype.card_fin,FifthComplex.rank_four]

theorem allSeedJet_linear_combination (k n : ℕ) :
    ∃ a : Fin 4 → K, ∑ i, a i • allSeedJet (k+i.val) = allSeedJet n := by
  have hm : seedVector n ∈
      Submodule.span K (Set.range (fun i : Fin 4 => seedVector (k+i.val))) := by
    rw [seedVector_shifted_span]
    trivial
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  refine ⟨a,?_⟩
  simpa only [map_sum,map_smul,allSeedJet] using congrArg seedFunctional ha

/-- The field of all fifth seed derivatives over the entire quartic
augmented solution field, in the actual joint differential field. -/
def allDerivativeField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range (fun n : ℕ => fifthEmbedding (allSeedJet n)))

theorem shifted_seed_jets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField
      (Set.range (fun i : Fin 4 => fifthEmbedding (allSeedJet (k+i.val)))) =
      allDerivativeField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨a,ha⟩ := allSeedJet_linear_combination k n
    change fifthEmbedding (allSeedJet n) ∈ _
    rw [← ha,map_sum]
    apply IntermediateField.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul,fifthEmbedding.commutes]
    apply IntermediateField.mul_mem
    · rw [IsScalarTower.algebraMap_apply K quarticField Extension]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin quarticField _ ⟨i,rfl⟩

theorem allDerivativeField_eq_seedJetField : allDerivativeField = seedJetField := by
  rw [← shifted_seed_jets_generate 0]
  simp only [Nat.zero_add,allSeedJet_initial,seedJetField]

/-- The exact relative transcendence degree of the complete fifth seed
derivative field is four. -/
theorem allDerivativeField_trdeg : Algebra.trdeg quarticField allDerivativeField = 4 := by
  rw [allDerivativeField_eq_seedJetField]
  exact seedJetField_trdeg

local instance : Algebra quarticField allDerivativeField :=
  allDerivativeField.toSubalgebra.algebra

local instance : FaithfulSMul quarticField allDerivativeField :=
  (faithfulSMul_iff_algebraMap_injective quarticField allDerivativeField).mpr
    (algebraMap quarticField allDerivativeField).injective

def shiftedSeedJets (k : ℕ) (i : Fin 4) : allDerivativeField :=
  ⟨fifthEmbedding (allSeedJet (k+i.val)),
    IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩⟩

theorem shiftedSeedJets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField (Set.range (shiftedSeedJets k)) = ⊤ := by
  apply IntermediateField.lift_injective allDerivativeField
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  exact shifted_seed_jets_generate k

private theorem shiftedSeedJets_algebraic (k : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin quarticField (Set.range (shiftedSeedJets k)))
      allDerivativeField := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin quarticField (Set.range (shiftedSeedJets k)) := by
    rw [shiftedSeedJets_generate]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := allDerivativeField)
    (⟨x,hx⟩ : IntermediateField.adjoin quarticField (Set.range (shiftedSeedJets k)))

/-- Every four consecutive fifth derivatives are a transcendence basis
over the whole augmented quartic field. -/
theorem shiftedSeedJets_transcendenceBasis (k : ℕ) :
    IsTranscendenceBasis quarticField (shiftedSeedJets k) := by
  let := shiftedSeedJets_algebraic k
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite quarticField
    (shiftedSeedJets k)
  simp [allDerivativeField_trdeg]

theorem shifted_seed_jets_independent (k : ℕ) :
    AlgebraicIndependent quarticField
      (fun i : Fin 4 => fifthEmbedding (allSeedJet (k+i.val))) := by
  exact (shiftedSeedJets_transcendenceBasis k).1.map'
    (f := allDerivativeField.val) allDerivativeField.val.injective

local instance : Algebra quarticField (FractionRing (MvPolynomial (Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField) (R := MvPolynomial (Fin 4) quarticField)

/-- Any shifted quartet gives an exact rational-function presentation of
the complete relative derivative field. -/
def allDerivativeFieldRationalEquiv (k : ℕ) :
    FractionRing (MvPolynomial (Fin 4) quarticField) ≃ₐ[quarticField] allDerivativeField :=
  (shifted_seed_jets_independent k).aevalEquivField.trans
    (IntermediateField.equivOfEq (shifted_seed_jets_generate k))

/-- The complete quartic solution field is closed under the actual
derivation of the joint field. -/
theorem quarticField_derivative (x : Extension) (hx : x ∈ quarticField) :
    x′ ∈ quarticField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : K => ⟨a′,deriv_algebraMap a⟩) (le_refl quarticField) ?_ hx
  rintro _ ⟨i,rfl⟩
  apply IntermediateField.algebra_adjoin_le_adjoin K _
  exact derivative_mem_solutionRing QuarticCompanionAffine.augmentedMatrix quarticUnit
    quarticUnit_equation _ (coordinate_mem_solutionRing quarticUnit i)

/-- Adjoining every fifth derivative gives a differential field over the
already differential complete quartic factor. -/
theorem allDerivativeField_derivative (x : Extension) (hx : x ∈ allDerivativeField) :
    x′ ∈ allDerivativeField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : quarticField => ⟨⟨(a : Extension)′,quarticField_derivative a a.property⟩,rfl⟩)
    (le_refl allDerivativeField) ?_ hx
  rintro _ ⟨n,rfl⟩
  rw [embedded_allSeedJet_succ]
  exact IntermediateField.subset_adjoin quarticField _ ⟨n+1,rfl⟩

end
end BinomialPowerSums.QuarticCompanionFifthRelative


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthOriginBridgeContinuation.lean

/-!
# The original fifth seed in the same comparison as the quartic companion

The published fifth origin solution ring includes into the right block of
the actual augmented joint origin system. Composing this inclusion with
the same differential comparison used for the quartic companion gives a
specific embedding of the full fifth solution field.

Every fifth seed derivative is identified with an explicit element of the
joint origin ring whose ambient value is the original formal series. The
relative independence theorem therefore applies to the actual two origin
families through one comparison, without preserving a selected conifold
column by assumption.
-/

namespace BinomialPowerSums.QuarticCompanionFifthOriginBridge

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.originDifferential
set_option backward.isDefEq.respectTransparency false

namespace Origin

open QuarticFifthJoint.Origin QuarticCompanionFifthRelative
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.constantAlgebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] QuarticFifthJoint.Origin.constantTower
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

abbrev Ring := QuarticCompanionFifthTransport.Origin.Ring
abbrev FifthRing := FifthSolutionRingComparison.OriginRing

theorem fifthRing_mem (a : FifthRing) :
    QuarticFifthJoint.Origin.fifthInclusion a ∈ Ring := by
  have hm : QuarticFifthJoint.Origin.fifthInclusion (a : FifthSolutionField.Extension) ∈
      FifthRing.map QuarticFifthJoint.Origin.fifthInclusion :=
    Subalgebra.mem_map.mpr ⟨a,a.property,rfl⟩
  rw [image_solutionRing] at hm
  exact solutionRing_directSum_right QuarticCompanionFifthJoint.Origin.quarticUnit
    QuarticFifthJoint.Origin.fifthUnit hm

/-- The published actual fifth origin ring sits in the right joint block. -/
def fifthRingMap : FifthRing →ₐ[K] Ring :=
  (QuarticFifthJoint.Origin.fifthInclusion.comp FifthRing.val).codRestrict Ring fifthRing_mem

theorem fifthRingMap_injective : Function.Injective fifthRingMap := by
  intro a b h
  apply Subtype.ext
  apply QuarticFifthJoint.Origin.fifthInclusion.injective
  exact congrArg (fun x : Ring => (x : Ambient)) h

theorem fifthRingMap_differential (a : FifthRing) :
    fifthRingMap a′ = (fifthRingMap a)′ := by
  apply Subtype.ext
  have hs := solutionRing_derivative_coe FifthSolutionField.systemMatrix
    FifthSolutionRingComparison.originUnit FifthSolutionRingComparison.origin_equation a
  have ht := solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
    QuarticCompanionFifthJoint.Origin.fundamentalUnit
    QuarticCompanionFifthJoint.Origin.equation (fifthRingMap a)
  exact (congrArg QuarticFifthJoint.Origin.fifthInclusion hs).trans
    ((QuarticFifthJoint.Origin.fifthInclusion_differential
      (a : FifthSolutionField.Extension)).symm.trans ht.symm)

/-- All derivatives of the actual fifth seed already lie in its
fundamental solution ring, before passing to fractions. -/
theorem allSeedJet_mem (n : ℕ) : allSeedJet n ∈ FifthRing := by
  induction n with
  | zero =>
    rw [show allSeedJet 0 = seedJet 0 from allSeedJet_initial 0]
    change (1/6 : FifthSolutionField.Extension) *
      FifthSolutionField.fundamentalMatrix 0 3 ∈ FifthRing
    apply FifthRing.mul_mem
    · have h := FifthRing.algebraMap_mem (1/6 : K)
      simpa only [map_div₀,map_one,map_ofNat] using h
    · exact coordinate_mem_solutionRing FifthSolutionRingComparison.originUnit (.inl (0,3))
  | succ n ih =>
    rw [← allSeedJet_succ]
    exact derivative_mem_solutionRing FifthSolutionField.systemMatrix
      FifthSolutionRingComparison.originUnit FifthSolutionRingComparison.origin_equation
      (allSeedJet n) ih

def seedRingJet (n : ℕ) : FifthRing := ⟨allSeedJet n,allSeedJet_mem n⟩

theorem seedRingJet_derivative (n : ℕ) : (seedRingJet n)′ = seedRingJet (n+1) := by
  apply Subtype.ext
  exact (solutionRing_derivative_coe FifthSolutionField.systemMatrix
    FifthSolutionRingComparison.originUnit FifthSolutionRingComparison.origin_equation
    (seedRingJet n)).trans (allSeedJet_succ n)

/-- A concrete original fifth derivative inside the actual joint origin ring. -/
def sourceSeedJet (n : ℕ) : Ring := fifthRingMap (seedRingJet n)

theorem sourceSeedJet_value (n : ℕ) :
    (sourceSeedJet n : Ambient) =
      copy (QuarticJet.Frobenius.coefficient (complexJet n)) := by
  change copy (allSeedJet n : E) = _
  rw [allSeedJet_origin_value]

theorem sourceSeedJet_derivative (n : ℕ) :
    (sourceSeedJet n)′ = sourceSeedJet (n+1) := by
  rw [sourceSeedJet, ← fifthRingMap_differential, seedRingJet_derivative]
  rfl

end Origin

open QuarticCompanionFifthRelative
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower

local instance : Algebra Origin.FifthRing (FractionRing Origin.FifthRing) :=
  OreLocalization.instAlgebra
local instance : Algebra K (FractionRing Origin.FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := Origin.FifthRing)
local instance : Algebra quarticField Extension := quarticField.toAlgebra

/-- Use the same joint comparison as the actual quartic companion. -/
def fifthToJoint : Origin.FifthRing →ₐ[K] Extension :=
  QuarticCompanionFifthTransport.jointMap.comp Origin.fifthRingMap

theorem fifthToJoint_injective : Function.Injective fifthToJoint :=
  QuarticCompanionFifthTransport.jointMap_injective.comp Origin.fifthRingMap_injective

theorem fifthToJoint_differential (a : Origin.FifthRing) :
    fifthToJoint a′ = (fifthToJoint a)′ := by
  change QuarticCompanionFifthTransport.jointMap (Origin.fifthRingMap a′) =
    (QuarticCompanionFifthTransport.jointMap (Origin.fifthRingMap a))′
  rw [Origin.fifthRingMap_differential, QuarticCompanionFifthTransport.jointMap_differential]

def fifthFractionMap : FractionRing Origin.FifthRing →ₐ[K] Extension :=
  DifferentialFraction.embedding fifthToJoint fifthToJoint_injective

theorem fifthFractionMap_differential (a : FractionRing Origin.FifthRing) :
    fifthFractionMap a′ = (fifthFractionMap a)′ :=
  DifferentialFraction.embedding_differential fifthToJoint fifthToJoint_injective
    fifthToJoint_differential a

/-- The fifth field embedding induced by the actual augmented joint
origin comparison, rather than by a separately chosen local comparison. -/
def actualFifthEmbedding : FifthSolutionField.Extension →ₐ[K] Extension :=
  fifthFractionMap.comp FifthSolutionRingComparison.originFractionEquiv.symm.toAlgHom

theorem actualFifthEmbedding_differential (a : FifthSolutionField.Extension) :
    actualFifthEmbedding a′ = (actualFifthEmbedding a)′ := by
  have hs : FifthSolutionRingComparison.originFractionEquiv.symm a′ =
      (FifthSolutionRingComparison.originFractionEquiv.symm a)′ := by
    apply FifthSolutionRingComparison.originFractionEquiv.injective
    simpa only [AlgEquiv.apply_symm_apply] using
      (FifthSolutionRingComparison.originFractionEquiv_differential
        (FifthSolutionRingComparison.originFractionEquiv.symm a)).symm
  change fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm a′) =
    (fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm a))′
  rw [hs,fifthFractionMap_differential]

theorem actualFifthEmbedding_ring (a : Origin.FifthRing) :
    actualFifthEmbedding (a : FifthSolutionField.Extension) =
      QuarticCompanionFifthTransport.jointMap (Origin.fifthRingMap a) := by
  have hs : FifthSolutionRingComparison.originFractionEquiv.symm
      (a : FifthSolutionField.Extension) =
      algebraMap Origin.FifthRing (FractionRing Origin.FifthRing) a := by
    apply FifthSolutionRingComparison.originFractionEquiv.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (FifthSolutionRingComparison.originFractionMap_algebraMap a).symm
  change fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm
    (a : FifthSolutionField.Extension)) = _
  rw [hs]
  exact DifferentialFraction.embedding_algebraMap fifthToJoint fifthToJoint_injective a

/-- The image of an actual original fifth seed derivative under the
same comparison that transports the canonical quartic companion. -/
def transportedSeedJet (n : ℕ) : Extension :=
  QuarticCompanionFifthTransport.jointMap (Origin.sourceSeedJet n)

theorem actualFifthEmbedding_allSeedJet (n : ℕ) :
    actualFifthEmbedding (allSeedJet n) = transportedSeedJet n :=
  actualFifthEmbedding_ring (Origin.seedRingJet n)

theorem transportedSeedJet_derivative (n : ℕ) :
    (transportedSeedJet n)′ = transportedSeedJet (n+1) := by
  rw [transportedSeedJet, ← QuarticCompanionFifthTransport.jointMap_differential,
    Origin.sourceSeedJet_derivative]
  rfl

/-- Four original fifth seed jets are independent over the complete
augmented quartic factor transported through that very same comparison. -/
theorem four_actual_fifth_jets_independent :
    AlgebraicIndependent quarticField (fun i : Fin 4 => transportedSeedJet i.val) := by
  have h := four_seed_jets_of_embedding actualFifthEmbedding actualFifthEmbedding_differential
  simpa only [← allSeedJet_initial, actualFifthEmbedding_allSeedJet] using h

local instance : Algebra QuarticCompanionFifthTransport.Origin.QuarticRing Origin.Ring :=
  QuarticCompanionFifthTransport.Origin.quarticInclusion.toRingHom.toAlgebra

/-- The same quartic coefficients, viewed in the relative base field. -/
def originCoefficientMap : QuarticCompanionFifthTransport.Origin.QuarticRing →+* quarticField :=
  (QuarticCompanionFifthTransport.factorMap.codRestrict quarticField.toSubalgebra
    QuarticCompanionFifthTransport.factorMap_mem_quarticField).toRingHom

theorem originCoefficientMap_injective : Function.Injective originCoefficientMap := by
  intro a b h
  apply QuarticCompanionFifthTransport.factorMap_injective
  exact congrArg (fun x : quarticField => (x : Extension)) h

/-- Independence is also stated directly in the original joint ring,
with coefficients in the complete original augmented quartic solution
ring. All four displayed elements have their actual series values by
`Origin.sourceSeedJet_value`. -/
theorem four_source_fifth_jets_independent :
    AlgebraicIndependent QuarticCompanionFifthTransport.Origin.QuarticRing
      (fun i : Fin 4 => Origin.sourceSeedJet i.val) := by
  apply four_actual_fifth_jets_independent.of_ringHom_of_comp_eq
    originCoefficientMap QuarticCompanionFifthTransport.jointMap.toRingHom
    originCoefficientMap_injective
  ext a
  rfl

end
end BinomialPowerSums.QuarticCompanionFifthOriginBridge


-- SOURCE: BinomialPowerSums/QuarticCompanionFifthActualDerivativeField.lean

/-!
# The complete derivative field for the actual common-origin comparison

Both the original quartic companion and the original fifth seed are
transported through one joint differential comparison. The fifth seed's
complete derivative field over the complete augmented quartic factor is
rational of relative degree four. Every four consecutive derivatives
give a transcendence basis and generate the entire field.
-/

namespace BinomialPowerSums.QuarticCompanionFifthOriginBridge

open RelativePeriodAlgebra FifthComplex DifferentialMatrix QuarticCompanionFifthRelative
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

local instance : CommRing Ring := inferInstance
local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction
local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Algebra K quarticField := quarticField.toSubalgebra.algebra
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem transportedSeedJet_linear_combination (k n : ℕ) :
    ∃ a : Fin 4 → K, ∑ i, a i • transportedSeedJet (k+i.val) = transportedSeedJet n := by
  obtain ⟨a,ha⟩ := allSeedJet_linear_combination k n
  refine ⟨a,?_⟩
  simpa only [map_sum,map_smul,actualFifthEmbedding_allSeedJet] using
    congrArg actualFifthEmbedding ha

/-- The complete fifth seed derivative field over the actual augmented
quartic factor, using the same original comparison for both families. -/
def actualDerivativeField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range transportedSeedJet)

def actualSeedJetField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField
    (Set.range (fun i : Fin 4 => transportedSeedJet i.val))

theorem actualSeedJetField_trdeg : Algebra.trdeg quarticField actualSeedJetField = 4 := by
  simpa only [actualSeedJetField,Fintype.card_fin,Nat.cast_ofNat] using
    QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
      (fun i : Fin 4 => transportedSeedJet i.val) four_actual_fifth_jets_independent

theorem actual_shifted_jets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField
      (Set.range (fun i : Fin 4 => transportedSeedJet (k+i.val))) =
      actualDerivativeField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨a,ha⟩ := transportedSeedJet_linear_combination k n
    rw [← ha]
    apply IntermediateField.sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply IntermediateField.mul_mem
    · rw [IsScalarTower.algebraMap_apply K quarticField Extension]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin quarticField _ ⟨i,rfl⟩

theorem actualDerivativeField_eq_actualSeedJetField :
    actualDerivativeField = actualSeedJetField := by
  rw [← actual_shifted_jets_generate 0]
  simp only [Nat.zero_add,actualSeedJetField]

/-- The actual original fifth seed contributes exact relative derivative
transcendence degree four over the transported augmented quartic factor. -/
theorem actualDerivativeField_trdeg :
    Algebra.trdeg quarticField actualDerivativeField = 4 := by
  rw [actualDerivativeField_eq_actualSeedJetField]
  exact actualSeedJetField_trdeg

local instance : Algebra quarticField actualDerivativeField :=
  actualDerivativeField.toSubalgebra.algebra

local instance : FaithfulSMul quarticField actualDerivativeField :=
  (faithfulSMul_iff_algebraMap_injective quarticField actualDerivativeField).mpr
    (algebraMap quarticField actualDerivativeField).injective

def shiftedActualSeedJets (k : ℕ) (i : Fin 4) : actualDerivativeField :=
  ⟨transportedSeedJet (k+i.val),
    IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩⟩

theorem shiftedActualSeedJets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField (Set.range (shiftedActualSeedJets k)) = ⊤ := by
  apply IntermediateField.lift_injective actualDerivativeField
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  exact actual_shifted_jets_generate k

private theorem shiftedActualSeedJets_algebraic (k : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin quarticField (Set.range (shiftedActualSeedJets k)))
      actualDerivativeField := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin quarticField (Set.range (shiftedActualSeedJets k)) := by
    rw [shiftedActualSeedJets_generate]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := actualDerivativeField)
    (⟨x,hx⟩ : IntermediateField.adjoin quarticField (Set.range (shiftedActualSeedJets k)))

theorem shiftedActualSeedJets_transcendenceBasis (k : ℕ) :
    IsTranscendenceBasis quarticField (shiftedActualSeedJets k) := by
  let := shiftedActualSeedJets_algebraic k
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite quarticField
    (shiftedActualSeedJets k)
  simp [actualDerivativeField_trdeg]

theorem actual_shifted_jets_independent (k : ℕ) :
    AlgebraicIndependent quarticField
      (fun i : Fin 4 => transportedSeedJet (k+i.val)) :=
  (shiftedActualSeedJets_transcendenceBasis k).1.map'
    (f := actualDerivativeField.val) actualDerivativeField.val.injective

local instance : Algebra quarticField (FractionRing (MvPolynomial (Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField) (R := MvPolynomial (Fin 4) quarticField)

/-- Every shifted quartet gives exact rational coordinates for the whole
relative derivative field of the original fifth seed. -/
def actualDerivativeFieldRationalEquiv (k : ℕ) :
    FractionRing (MvPolynomial (Fin 4) quarticField) ≃ₐ[quarticField] actualDerivativeField :=
  (actual_shifted_jets_independent k).aevalEquivField.trans
    (IntermediateField.equivOfEq (actual_shifted_jets_generate k))

theorem actualDerivativeField_derivative (x : Extension) (hx : x ∈ actualDerivativeField) :
    x′ ∈ actualDerivativeField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : quarticField => ⟨⟨(a : Extension)′,quarticField_derivative a a.property⟩,rfl⟩)
    (le_refl actualDerivativeField) ?_ hx
  rintro _ ⟨n,rfl⟩
  rw [transportedSeedJet_derivative]
  exact IntermediateField.subset_adjoin quarticField _ ⟨n+1,rfl⟩

end
end BinomialPowerSums.QuarticCompanionFifthOriginBridge
