import BinomialPowerSums.SeedGaloisProperties
import BinomialPowerSums.SeedGaloisSolutions
import BinomialPowerSums.SeedJordanRestored
import BinomialPowerSums.SeedJordanHalfTurn

/-!
# Differential Galois representations of both seed families

For each exponent at least two we construct the solution field of the
actual seed connection, represented on the restored logarithmic solutions.
We prove faithfulness, the fixed-field theorem and irreducibility, and
exhibit an element with the full Jordan pattern at zero. For signed rows
the automorphism includes the deck involution of the quadratic cover.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan SeedFactorialContinuation SeedScalarProductRankContinuation
  ComplexSeed
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 5000

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential L := ⟨CompanionJets.laurentD⟩


private theorem constant_zero (c : ℂ) : (algebraMap ℂ K c)′ = 0 := by
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,parameter_polynomial,
    Polynomial.derivative_C,map_zero]

variable (r : ℕ) (hr : 2 ≤ r)

private def basis (W : Submodule ℂ (LogSeries ℂ)) {m : ℕ}
    (hm : 0 < m) (hw : Module.finrank ℂ W = m) : Module.Basis (Fin m) ℂ W := by
  have := FiniteDimensional.of_finrank_pos (hm.trans_eq hw.symm)
  exact Module.finBasisOfFinrankEq ℂ W hw

private theorem inj (W : Submodule ℂ (LogSeries ℂ))
    (h : ∀ f ∈ W,Bounded f) : Function.Injective (realize.comp W.subtype) :=
  fun f g he => Subtype.ext ((realize_inj (h _ f.prop) (h _ g.prop)).mp he)

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
theorem ordinaryTower : @IsScalarTower ℂ K E (inferInstance : Algebra ℂ K).toSMul
    logarithmAlgebra.toSMul (inferInstance : Algebra ℂ E).toSMul := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply ℂ L E]
  change _ = QuarticJet.Frobenius.coefficient (algebraMap K L (algebraMap ℂ K c))
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
  change _ = QuarticJet.Frobenius.coefficient (((Polynomial.C c) : K) : L)
  rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C,LaurentSeries.algebraMap_apply,RatFunc.algebraMap_C]
  rfl

attribute [local instance] ordinaryTower

private theorem ordinary_constants (x : E) : x′ = 0 ↔ ∃ c : ℂ,x = algebraMap ℂ E c := by
  refine ⟨FormalLog.Constants.logarithm_constants x,?_⟩
  rintro ⟨c,rfl⟩
  rw [IsScalarTower.algebraMap_apply ℂ K E,deriv_algebraMap,constant_zero,map_zero]

include hr in
theorem ordinary_rank : Module.finrank ℂ (restoredProductSpace (K := ℂ) r) = (r+1)^2/8 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact restoredProductSpace_finrank s

/-- The columns are the jets of an actual basis of restored solutions. -/
def ordinaryFrame : Frame ((r+1)^2/8) E :=
  makeFrame (ordinary_least r hr) (Nat.div_pos (by nlinarith) (by decide))
    (basis _ (Nat.div_pos (by nlinarith) (by decide)) (ordinary_rank r hr))
    (realize.comp (restoredProductSpace r).subtype)
    (inj _ (fun _ hf => bounded_ordinary hr hf)) ordinary_constants
    (fun f R hR => ordinary_equation r hr R hR f.val f.prop)

theorem ordinary_galois :
    GaloisProperties (ordinaryFrame r hr) (@ordinaryHeight r) (fun _ => 1) := by
  refine properties (ordinary_least r hr) (ordinary_simple r hr) _ _ _ _ _ _
    ⟨FifthComplex.turn,FifthComplex.turn_derivative⟩ ?_
    (ordinary_restored hr (c := 1) one_ne_zero)
  intro f g hg
  change FifthComplex.turn (realize f.val) = realize g.val
  rw [hg,realize_turn (bounded_ordinary hr f.prop)]

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

private theorem alternating_constants (x : E) : x′ = 0 ↔ ∃ c : ℂ,x = algebraMap ℂ E c := by
  refine ⟨signed_constants,?_⟩
  rintro ⟨c,rfl⟩
  rw [← signedMap_constant]
  change signedDerivative _ = 0
  rw [signedMap_derivative,constant_zero,map_zero]

include hr in
theorem alternating_rank :
    Module.finrank ℂ (restoredAlternatingProductSpace (K := ℂ) r) = r^2/4 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact restoredAlternatingProductSpace_finrank s

/-- The base embedding sends z to −x². The rows use derivatives in z. -/
def alternatingFrame : Frame (r^2/4) E :=
  makeFrame (alternating_least r hr) (Nat.div_pos (by nlinarith) (by decide))
    (basis _ (Nat.div_pos (by nlinarith) (by decide)) (alternating_rank r hr))
    (realize.comp (restoredAlternatingProductSpace r).subtype)
    (inj _ (fun _ hf => bounded_alternating hr hf)) alternating_constants
    (fun f R hR => alternating_equation r hr R hR f.val f.prop)

theorem alternating_galois :
    GaloisProperties (alternatingFrame r hr) (@alternatingHeight r)
      (fun j => (-1:ℂ)^j.val) := by
  refine properties (alternating_least r hr) (alternating_simple r hr) _ _ _ _ _ _
    ⟨halfTurn,halfTurn_derivative⟩ ?_ (alternating_restored hr (c := 1) one_ne_zero)
  intro f g hg
  change halfTurn (realize f.val) = realize g.val
  rw [hg,realize_halfTurn (bounded_alternating hr f.prop)]

end Alternating

end
end BinomialPowerSums.SeedGalois
