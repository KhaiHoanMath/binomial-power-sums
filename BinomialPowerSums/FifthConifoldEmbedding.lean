import BinomialPowerSums.FifthConifoldTranslations
import BinomialPowerSums.LowerEulerSystems

/-!
# A pointed conifold realization and the regular lower system

The chosen origin--conifold comparison embeds the actual fifth-power
solution field in the conifold logarithm field. This embedding
intertwines every conifold translation. The complete lower system has
an invertible power-series fundamental matrix there, fixed by all
these translations.
-/

namespace BinomialPowerSums.FifthConifoldEmbedding

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open FifthSolutionRingComparison FifthConifoldTransport FifthConifoldTranslations
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra FifthSolutionField.constantAlgebra
attribute [local instance] FifthSolutionField.constantTower
attribute [local instance] conifoldDifferential DifferentialFraction.differential
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 600000

local instance conifoldEmbeddingLaurentDifferential : Differential ConifoldField.Laurent :=
  ⟨CompanionJets.laurentD⟩
local instance conifoldEmbeddingLaurentCharZero : CharZero ConifoldField.Laurent :=
  charZero_of_injective_algebraMap (algebraMap ℂ ConifoldField.Laurent).injective
local instance conifoldEmbeddingFieldDifferential : Differential ConifoldField.Field :=
  ⟨ConifoldField.originalDerivative⟩
local instance conifoldEmbeddingFractionAlgebra : Algebra ConifoldRing (FractionRing ConifoldRing) :=
  OreLocalization.instAlgebra
local instance conifoldEmbeddingFractionBaseAlgebra : Algebra K (FractionRing ConifoldRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := ConifoldRing)

/-- Evaluation of the abstract conifold fraction field in its formal ambient field. -/
def fractionEmbedding : FractionRing ConifoldRing →ₐ[K] ConifoldField.Field :=
  DifferentialFraction.embedding ConifoldRing.val Subtype.val_injective

theorem fractionEmbedding_algebraMap (a : ConifoldRing) :
    fractionEmbedding (algebraMap ConifoldRing (FractionRing ConifoldRing) a) =
      (a : ConifoldField.Field) :=
  DifferentialFraction.embedding_algebraMap ConifoldRing.val Subtype.val_injective a

theorem fractionEmbedding_differential (a : FractionRing ConifoldRing) :
    fractionEmbedding a′ = (fractionEmbedding a)′ :=
  DifferentialFraction.embedding_differential ConifoldRing.val Subtype.val_injective
    (fun _ => rfl) a

theorem fractionEmbedding_translation (t : ℂ) (a : FractionRing ConifoldRing) :
    fractionEmbedding (fractionTranslation t a) = ambientTranslation t (fractionEmbedding a) := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective ConifoldRing a
  simp only [fractionTranslation,map_div₀,DifferentialFraction.equivalence_algebraMap,
    fractionEmbedding_algebraMap]
  rfl

/-- The pointed embedding of the actual origin solution field at the conifold. -/
def embedding : FifthSolutionField.Extension →ₐ[K] ConifoldField.Field :=
  fractionEmbedding.comp comparison.symm.toAlgHom

theorem embedding_differential (a : FifthSolutionField.Extension) :
    embedding a′ = (embedding a)′ := by
  have hs : comparison.symm a′ = (comparison.symm a)′ := by
    apply comparison.injective
    simpa only [comparison.apply_symm_apply] using
      (comparison_differential (comparison.symm a)).symm
  change fractionEmbedding (comparison.symm a′) = (fractionEmbedding (comparison.symm a))′
  rw [hs,fractionEmbedding_differential]

theorem embedding_translation (t : ℂ) (a : FifthSolutionField.Extension) :
    embedding ((conifoldTranslation t).val a) = ambientTranslation t (embedding a) := by
  change fractionEmbedding (comparison.symm
    (comparison (fractionTranslation t (comparison.symm a)))) = _
  rw [comparison.symm_apply_apply,fractionEmbedding_translation]
  rfl

@[instance_reducible] def pointAlgebra : Algebra FifthSolutionField.Extension ConifoldField.Field :=
  embedding.toAlgebra

attribute [local instance] pointAlgebra

theorem pointTower : @IsScalarTower K FifthSolutionField.Extension ConifoldField.Field
    FifthSolutionField.baseAlgebra.toSMul pointAlgebra.toSMul
      FifthConifoldComplex.complexAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (fun a => (embedding.commutes a).symm)

theorem pointDifferentialAlgebra :
    DifferentialAlgebra FifthSolutionField.Extension ConifoldField.Field where
  deriv_algebraMap a := (embedding_differential a).symm

theorem pointConstantTower : @IsScalarTower ℂ FifthSolutionField.Extension ConifoldField.Field
    FifthSolutionField.constantAlgebra.toSMul pointAlgebra.toSMul
      (inferInstance : Algebra ℂ ConifoldField.Field).toSMul := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply ℂ K ConifoldField.Field]
  exact (embedding.commutes (algebraMap ℂ K c)).symm

/-- The complete lower fundamental matrix is ordinary at the conifold. -/
def lowerUnit : (Matrix LowerEulerSystems.Index LowerEulerSystems.Index ConifoldField.Field)ˣ :=
  LowerEulerSystems.mappedConifoldFundamental ConifoldField.embed

theorem lowerUnit_translation (t : ℂ) (i j : LowerEulerSystems.Index) :
    ambientTranslation t (lowerUnit.val i j) = lowerUnit.val i j :=
  ambientTranslation_embed t _

theorem parameter_value : ConifoldField.embed (LowerEulerSystems.conifoldParameter (K := ℂ)) =
    algebraMap K ConifoldField.Field RatFunc.X := by
  change ConifoldField.coefficient (PrimeJet.emb LowerEulerSystems.conifoldParameter) =
    ConifoldField.coefficient (FifthConifoldComplex.baseMap RatFunc.X)
  congr 1
  change PrimeJet.emb LowerEulerSystems.conifoldParameter =
    (algebraMap K L) (FifthConifoldComplex.affineRational RatFunc.X)
  rw [← RatFunc.algebraMap_X,FifthConifoldComplex.affineRational,
    IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp only [FifthConifoldComplex.affinePolynomial,
    Polynomial.algEquivCMulXAddC_apply,Polynomial.aeval_X]
  change PrimeJet.emb LowerEulerSystems.conifoldParameter =
    (((Polynomial.C (1/32 : ℂ)*Polynomial.X+Polynomial.C (1/32) : Polynomial ℂ) : K) : L)
  rw [← RatFunc.coe_coe]
  congr 1
  simp only [LowerEulerSystems.conifoldParameter,Polynomial.coe_add,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X]
  ring

theorem lowerUnit_equation : derivative (lowerUnit :
    Matrix LowerEulerSystems.Index LowerEulerSystems.Index ConifoldField.Field) =
    LowerEulerSystems.ordinaryRationalMatrix.map (algebraMap K ConifoldField.Field)*lowerUnit := by
  apply LowerEulerSystems.mappedConifoldFundamental_equation
    ConifoldField.embed (algebraMap K ConifoldField.Field) parameter_value
  intro s
  change ConifoldField.originalDerivative (ConifoldField.embed s) = _
  rw [ConifoldField.originalDerivative,Derivation.smul_apply,smul_eq_mul,
    ConifoldField.localDerivative_embed]

end
end BinomialPowerSums.FifthConifoldEmbedding
