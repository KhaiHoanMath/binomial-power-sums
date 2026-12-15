import BinomialPowerSums.QuarticCompanionFifthRelativeEmbedding
import BinomialPowerSums.QuarticRepresentativeDerivativeFields
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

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
