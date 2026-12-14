import BinomialPowerSums.FifthCompanionAugmentedSystem
import BinomialPowerSums.FifthRationalCorrection
import BinomialPowerSums.SeedTranscendence

/-!
# Nonsplitting of the two actual inhomogeneous fifth-power companions

No nonzero complex linear combination of the two positive canonical
companion functionals takes all its values in the homogeneous fifth-power
solution field. Rational inhomogeneous defects give homogeneous Galois
differences. The actual symplectic central involution and origin fixed
space then force a rational correction plus a scalar seed, contradicting
the proved algebraic independence of the three canonical companions.
-/

namespace BinomialPowerSums.FifthCompanionAffine

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthSolutionField
open CompanionJets PrimeJet Companions
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
attribute [local instance] rationalDifferentialAlgebra logarithmAlgebra
attribute [local instance] rationalLogarithmTower laurentLogarithmTower logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.inclusionDifferentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthSolutionField.constantInclusionTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 2000

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- A complex linear combination of the two positive companion functionals. -/
def combination (a b : ℂ) : FifthComplex.Module →ₗ[K] E :=
  algebraMap ℂ E a • FifthCompanionAffine.functional (ordinaryCompanion 5 1)+
    algebraMap ℂ E b • FifthCompanionAffine.functional (ordinaryCompanion 5 2)

@[simp] theorem combination_apply (a b : ℂ) (v : FifthComplex.Module) :
    combination a b v =
      algebraMap ℂ E a * FifthCompanionAffine.functional (ordinaryCompanion 5 1) v+
      algebraMap ℂ E b * FifthCompanionAffine.functional (ordinaryCompanion 5 2) v := rfl

private theorem ambient_constant_derivative (a : ℂ) :
    (algebraMap ℂ E a)′ = 0 := by
  rw [complex_constant_tower,deriv_algebraMap,base_constant_derivative,map_zero]

/-- The constant linear combination still has a rational defect. -/
theorem combination_defect_rational (a b : ℂ) (v : FifthComplex.Module) :
    ∃ q : K, (combination a b v)′-combination a b (connection.deriv v) =
      algebraMap K E q := by
  obtain ⟨p,hp⟩ := companion_log_defect_rational 1 v
  obtain ⟨q,hq⟩ := companion_log_defect_rational 2 v
  change (functional (ordinaryCompanion 5 1) v)′-
    functional (ordinaryCompanion 5 1) (connection.deriv v) = algebraMap K E p at hp
  change (functional (ordinaryCompanion 5 2) v)′-
    functional (ordinaryCompanion 5 2) (connection.deriv v) = algebraMap K E q at hq
  refine ⟨algebraMap ℂ K a*p+algebraMap ℂ K b*q,?_⟩
  have hadd (x y : E) : (x+y)′ = x′+y′ :=
    Derivation.map_add (Differential.deriv : Derivation ℤ E E) x y
  simp only [combination_apply,hadd,
    Derivation.leibniz,smul_eq_mul,ambient_constant_derivative,mul_zero,add_zero,
    RingHom.map_add,RingHom.map_mul,← complex_constant_tower]
  linear_combination (algebraMap ℂ E a)*hp+(algebraMap ℂ E b)*hq

/-- Origin monodromy fixes every such actual linear combination. -/
theorem combination_origin_fixed (a b : ℂ) (v : FifthComplex.Module) :
    FifthComplex.turn (combination a b v) = combination a b v := by
  have hadd (x y : E) : FifthComplex.turn (x+y) = FifthComplex.turn x+FifthComplex.turn y :=
    RingEquiv.map_add FifthComplex.turn.toRingEquiv x y
  have hmul (x y : E) : FifthComplex.turn (x*y) = FifthComplex.turn x*FifthComplex.turn y :=
    RingEquiv.map_mul FifthComplex.turn.toRingEquiv x y
  have h1 := companion_origin_fixed (1 : Fin 3) v
  have h2 := companion_origin_fixed (2 : Fin 3) v
  change FifthComplex.turn (functional (ordinaryCompanion 5 1) v) =
    functional (ordinaryCompanion 5 1) v at h1
  change FifthComplex.turn (functional (ordinaryCompanion 5 2) v) =
    functional (ordinaryCompanion 5 2) v at h2
  simp only [combination_apply,hadd,hmul,complex_constant_tower,AlgEquiv.commutes,h1,h2]

/-- The three canonical companion values in the common origin field. -/
def companionValues (j : Fin 3) : E :=
  FifthCompanionAffine.functional (ordinaryCompanion 5 j.val) (Pi.single 0 1)

theorem companionValues_independent : AlgebraicIndependent K companionValues := by
  have h := (LucasRelations.companions_independent (Label.ordinary 2)).map'
    (f := IsScalarTower.toAlgHom K L E) (algebraMap L E).injective
  change AlgebraicIndependent K (fun j : Fin 3 =>
    (IsScalarTower.toAlgHom K L E) (series (ordinaryCompanion 5 j.val))) at h
  have he : (fun j : Fin 3 =>
      (IsScalarTower.toAlgHom K L E) (series (ordinaryCompanion 5 j.val))) = companionValues := by
    funext j
    rw [companionValues,functional_single]
    rfl
  rwa [he] at h

/-- An affine relation among the actual three companion values has
zero coefficients at both positive companions. -/
private theorem positive_coefficients_zero (a b s : ℂ) (q : K)
    (h : algebraMap ℂ E a*companionValues 1+algebraMap ℂ E b*companionValues 2 =
      algebraMap K E q+algebraMap ℂ E s*(6*companionValues 0)) :
    a = 0 ∧ b = 0 := by
  let P : MvPolynomial (Fin 3) K :=
    MvPolynomial.C (algebraMap ℂ K a)*MvPolynomial.X 1+
    MvPolynomial.C (algebraMap ℂ K b)*MvPolynomial.X 2-
    MvPolynomial.C q-
    MvPolynomial.C (6*algebraMap ℂ K s)*MvPolynomial.X 0
  have hp : MvPolynomial.aeval companionValues P = 0 := by
    simp only [P,map_sub,map_add,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
      map_ofNat,← complex_constant_tower]
    linear_combination h
  have hz : P = 0 := (algebraicIndependent_iff.mp companionValues_independent) P hp
  have hq : q = 0 := by
    simpa [P] using congrArg (MvPolynomial.eval (0 : Fin 3 → K)) hz
  have ha : algebraMap ℂ K a = 0 := by
    simpa [P,hq,Pi.single_apply] using
      congrArg (MvPolynomial.eval (Pi.single (1 : Fin 3) (1 : K))) hz
  have hb : algebraMap ℂ K b = 0 := by
    simpa [P,hq,Pi.single_apply] using
      congrArg (MvPolynomial.eval (Pi.single (2 : Fin 3) (1 : K))) hz
  exact ⟨(algebraMap ℂ K).injective (ha.trans (map_zero _).symm),
    (algebraMap ℂ K).injective (hb.trans (map_zero _).symm)⟩

/-- No nonzero complex linear combination of the positive companion
functionals lies in the actual homogeneous solution field. -/
theorem combination_nonsplitting (a b : ℂ)
    (hmem : ∀ v : FifthComplex.Module, combination a b v ∈ FifthSolutionField.field) :
    a = 0 ∧ b = 0 := by
  let f : FifthComplex.Module →ₗ[K] Extension :=
    (combination a b).codRestrict FifthSolutionField.field.toSubalgebra.toSubmodule hmem
  have hrat (v : FifthComplex.Module) :
      ∃ q : K, (f v)′-f (connection.deriv v) = algebraMap K Extension q := by
    obtain ⟨q,hq⟩ := combination_defect_rational a b v
    exact ⟨q,Subtype.ext hq⟩
  have hhom (σ : Automorphism) :
      connection.IsSolution (σ.val.toLinearMap.comp f-f) := by
    intro v
    change (σ.val (f v)-f v)′ = σ.val (f (connection.deriv v))-f (connection.deriv v)
    rw [Derivation.map_sub (Differential.deriv : Derivation ℤ Extension Extension)
      (σ.val (f v)) (f v),σ.property]
    obtain ⟨q,hq⟩ := hrat v
    rw [sub_eq_iff_eq_add.mp hq,map_add,σ.val.commutes]
    ring
  have hfix (v : FifthComplex.Module) : originTurn.val (f v) = f v := by
    apply Subtype.ext
    exact combination_origin_fixed a b v
  obtain ⟨s,hs⟩ := FifthRationalCorrection.rational_plus_seed f hhom hfix
  obtain ⟨q,hq⟩ := hs (Pi.single 0 1)
  apply positive_coefficients_zero a b s q
  have he := congrArg (fun x : Extension => (x : E)) hq
  change combination a b (Pi.single 0 1) =
    algebraMap K E q+algebraMap K E (algebraMap ℂ K s)*(fundamentalMatrix 0 3 : E) at he
  rw [← complex_constant_tower,seed_column_value] at he
  have hseed : complexJet 0 = jet (ordinaryCompanion 5 0) 0 := by
    simp only [complexJet_eq_seedJet,Label.companion,Label.seedIndex,Nat.reduceAdd]
  rw [Fin.val_zero,hseed] at he
  simpa only [combination_apply,companionValues,functional_single,Fin.val_zero,
    Fin.val_one,show ((2 : Fin 3).val) = 2 from rfl] using he

/-- The separation formulation for the two-column translation block. -/
theorem constant_block_separation (c : Fin 2 → ℂ)
    (hmem : ∀ v : FifthComplex.Module,
      (∑ j : Fin 2, algebraMap ℂ E (c j)*
        FifthCompanionAffine.functional (ordinaryCompanion 5 j.succ.val) v)
          ∈ FifthSolutionField.field) : c = 0 := by
  have h := combination_nonsplitting (c 0) (c 1) (by
    intro v
    simpa [combination_apply,Fin.sum_univ_succ] using hmem v)
  funext i
  fin_cases i
  · exact h.1
  · exact h.2

end
end BinomialPowerSums.FifthCompanionAffine
