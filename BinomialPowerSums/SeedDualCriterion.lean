import BinomialPowerSums.SeedDualNonzero
import BinomialPowerSums.SeedDualConstant
import BinomialPowerSums.SeedConifoldCriterion

/-! # A natural nonzero constant pairing for every seed of maximal moment rank -/

namespace BinomialPowerSums.SeedDual

open Module TensorChains SeedJordan FifthComplex ComplexSeed SeedGalois QuarticJet.Frobenius
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 5000

local instance dualCritCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance dualCritDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance dualCritDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
attribute [local instance 2300] graphModule
attribute [local instance 2301] graphSMul

private def inclusion : L →ₗ[K] E where
  toFun := coefficient
  map_add' := map_add coefficient
  map_smul' a x := by
    rw [Algebra.smul_def,map_mul,RingHom.id_apply,Algebra.smul_def]
    rfl

private theorem compatible_inclusion : Compatible (fun x y => coefficient x = y) where
  zero := map_zero _
  one := map_one _
  sign := by simp
  add x y u v hx hu := by rw [map_add,hx,hu]
  mul x y u v hx hu := by rw [map_mul,hx,hu]

theorem criterion {r n : ℕ} [NeZero r] (a : ℂ) (hr : 2 ≤ r)
    (s : Fin n → L) (hi : LinearIndependent K s) (hs : ∀ i, s i ∈ spanW a r)
    (S : Submodule ℂ (Space ℂ r)) (hw : ∀ k, reduced a r k ∈ S)
    (hd : finrank ℂ S = n) (hc : (lower ℂ r ^ r) (corner r) ∈ S) :
    ∃ B : LinearMap.BilinForm E (L →ₗ[K] E), PairingCriterion n s B := by
  obtain ⟨U,hU,hv⟩ := exists_lift a hr
  obtain ⟨he,φ,hφ⟩ := specialize s hi (reduced a r) S hw hd hs _ hc
  refine ⟨form a U E, ⟨?_,?_,?_⟩⟩
  · let f : L →ₗ[K] L := LinearMap.id
    refine ⟨inclusion.comp f,inclusion.comp φ,?_⟩
    have hj : coefficient (raw a U f φ) = raw a U (inclusion.comp f) (inclusion.comp φ) :=
      raw_rel a hr U hv compatible_inclusion _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    change raw _ _ _ _ ≠ 0
    rw [← hj]
    exact (map_ne_zero_iff _ coefficient.injective).mpr (raw_nonzero a hr U hU φ hφ)
  · intro p q hp hq
    rw [← he] at hp hq
    exact FormalLog.Constants.logarithm_constants _ (raw_constant a hr U hU logDerivative p q hp hq)
  · intro R hK hadd hmul p q p' q' hp hq
    rw [← he] at hp hq
    have ht : Compatible R := ⟨by simpa using hK 0,by simpa using hK 1,
      by simpa using hK (-1),hadd,hmul⟩
    exact raw_rel a hr U hv ht p q p' q' hp hq

end
end BinomialPowerSums.SeedDual
