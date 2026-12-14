import BinomialPowerSums.FifthDerivativePairs
import BinomialPowerSums.SeedJetEquation

/-!
# The actual inhomogeneous fifth-power connection

Evaluate a coefficient vector of the rank-four seed module on the first
four derivatives of any canonical companion. The failure of this
functional to be horizontal is rational. This is proved by transferring
the seed's actual horizontal relation through the rational-output ideal,
so it uses the existing minimal connection without replacing its basis.
-/

namespace BinomialPowerSums.FifthCompanionAffine

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra DifferentialEquation
open FifthComplex CompanionJets PrimeJet Filter FactorCriterion OreProduct AperySpace Companions
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- Evaluate the first four ordinary jets of a rational sequence. -/
def jetFunctional (u : ℕ → ℚ) : FifthComplex.Module →ₗ[K] L where
  toFun v := ∑ i : Fin 4, algebraMap K L (v i) * jet u i.val
  map_add' v w := by simp [map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,
      ← Finset.mul_sum,Algebra.smul_def,RingHom.id_apply]

/-- The scalar differential operator measuring the failure of horizontality. -/
def defectOperator (v : FifthComplex.Module) : Fin 5 → K :=
  ![(v 0)′-connection.deriv v 0,
    (v 1)′+v 0-connection.deriv v 1,
    (v 2)′+v 1-connection.deriv v 2,
    (v 3)′+v 2-connection.deriv v 3,v 3]

/-- The defect is an operator of order at most four on the chosen series. -/
theorem defectOperator_value (u : ℕ → ℚ) (v : FifthComplex.Module) :
    differentialValue (defectOperator v) (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk u)) =
      laurentD (jetFunctional u v)-jetFunctional u (connection.deriv v) := by
  have hmap : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk u) =
      PowerSeries.mk (fun n ↦ (u n : ℂ)) := by ext n; simp
  rw [hmap]
  change (∑ i : Fin 5, algebraMap K L (defectOperator v i)*jet u i.val) = _
  simp only [jetFunctional,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Derivation.leibniz,
    smul_eq_mul,parameter_laurent,laurentD_jet,Fin.sum_univ_succ,defectOperator,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Fin.val_zero,
    Fin.val_succ,Nat.zero_add,Nat.reduceAdd,map_add,map_sub]
  norm_num
  rw [show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  ring

theorem seed_jetFunctional :
    jetFunctional (fun n ↦ (ordinary 5 n : ℚ)) = seedMap := by
  apply LinearMap.ext
  intro v
  simp only [jetFunctional,seedMap,LinearMap.coe_mk,AddHom.coe_mk,
    Algebra.smul_def,complexJet_eq_seedJet]
  simp only [Label.companion,Label.seedIndex,Nat.reduceAdd]
  rw [show ordinaryCompanion 5 0 = (fun n ↦ (ordinary 5 n : ℚ)) by
    funext n; exact ordinaryCompanion_zero 5 n]

theorem defectOperator_seed (v : FifthComplex.Module) :
    differentialValue (defectOperator v) complexSeed = 0 := by
  change differentialValue (defectOperator v)
    (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ (ordinary 5 n : ℚ))) = 0
  rw [defectOperator_value,seed_jetFunctional,seedMap_horizontal,sub_self]

/-- The exact rational-output transfer for every fifth-power representative. -/
theorem representative_transfer (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RationalOutputTransfer (PowerSeries.mk fun n ↦ (ordinary 5 n : ℚ)) (PowerSeries.mk u) := by
  let f := Label.ordinary 2
  have hm : HasLeastRecurrenceOrder f.source f.width := ordinary_least_order 5 (by decide)
  obtain ⟨P,_,hd,N,h⟩ := hm.1
  let Q := ofPolynomial f.width P
  have hl : Q (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q f.source :=
    (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N,h⟩)
  have ha : Ann Q (fun n ↦ (u n : ℂ)) :=
    (mem_rationalSolutions Q u).mp (by rw [f.solution_space Q hl hf]; exact hu)
  exact ordinary_rationalOutput_transfer (r := 5) (by decide) Q hl hm hf u ha hn

/-- The inhomogeneous defect of every actual fifth-power representative
belongs to the original rational parameter field. -/
theorem representative_defect_rational (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 2).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) (v : FifthComplex.Module) :
    ∃ b : K, laurentD (jetFunctional u v)-jetFunctional u (connection.deriv v) =
      algebraMap K L b := by
  obtain ⟨b,hb⟩ := ((representative_transfer u hu hn).complex (defectOperator v)).mpr
    (defectOperator_seed v)
  exact ⟨b,(defectOperator_value u v).symm.trans hb⟩

/-- The three canonical fifth-power companions have rational defects
for the same actual minimal connection. -/
theorem companion_defect_rational (j : Fin 3) (v : FifthComplex.Module) :
    ∃ b : K,
      laurentD (jetFunctional (ordinaryCompanion 5 j.val) v)-
        jetFunctional (ordinaryCompanion 5 j.val) (connection.deriv v) =
      algebraMap K L b :=
  representative_defect_rational _ ((Label.ordinary 2).companion_mem j)
    (companion_not_eventually_zero (Label.ordinary 2) j) v

end
end BinomialPowerSums.FifthCompanionAffine
