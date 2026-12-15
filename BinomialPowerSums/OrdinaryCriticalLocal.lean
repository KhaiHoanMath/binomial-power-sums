import BinomialPowerSums.OrdinaryCriticalEndpoint
import BinomialPowerSums.SeedBlocksLocal
import BinomialPowerSums.SignedCriticalNormal

/-!
# Local inertia acts by rank-one variations

For a frame over an extension of a translated Laurent field, its Taylor
hyperplane is defined over the base. Any differential automorphism fixing
that base and moving a matrix entry acts nontrivially, so the image of
its difference from the identity is exactly one-dimensional.
-/

namespace BinomialPowerSums.SeedGalois

open Module PrimeJet ComplexSeed CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 6500

local instance ocLocalDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance (priority := 2500) ocLocalModL : Module ℂ L := Algebra.toModule
local instance (priority := 2501) ocLocalSmulL : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul

theorem manyTaylor_label (f : Label) : ManyTaylor f.source f.order := by
  cases f with
  | ordinary s => exact ordinary_manyTaylor (s+3) (by omega)
  | alternating s => exact alternating_manyTaylor (s+3) (by omega)

variable {U : Type} [Field U] [Algebra K U] [Algebra ℂ U] [Differential U]
  [IsScalarTower ℂ K U] [DifferentialAlgebra K U]

omit [DifferentialAlgebra K U] in
private theorem variation_of_rank {n : ℕ} (B : Frame n U) (τ : automorphisms U)
    (hmove : ∃ i j, τ.val (B.matrix i j) ≠ B.matrix i j)
    (hr : finrank ℂ (LinearMap.range
      ((B.linearAction τ).toLinearMap - 1 : End ℂ (Fin n → ℂ))) ≤ 1) :
    RankOneElement (B.linearAction τ) := by
  obtain ⟨i,j,hij⟩ := hmove
  let x : Fin n → ℂ := Pi.single j 1
  have hx : B.linearAction τ x ≠ x := by
    intro h
    change (B.actionMatrix τ).mulVec x = x at h
    have hc (k) : B.actionMatrix τ k j = (Pi.single j 1 : Fin n → ℂ) k := by
      simpa [x,Matrix.mulVec_single_one] using congrFun h k
    apply hij
    rw [Frame.matrix,B.action_formula]
    simp [hc,Pi.single_apply]
  let D : End ℂ (Fin n → ℂ) := (B.linearAction τ).toLinearMap - 1
  have hD : D x ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨fun h => hx (by rw [h]; rfl),D x,hD,fun y => ?_⟩
  have hle : ℂ ∙ D x ≤ LinearMap.range D :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨x,rfl⟩)
  have he : ℂ ∙ D x = LinearMap.range D :=
    Submodule.eq_of_le_of_finrank_le hle (hr.trans_eq (finrank_span_singleton hD).symm)
  have hy : D y ∈ ℂ ∙ D x := he.symm ▸ (LinearMap.mem_range_self D y)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨t,ht.symm⟩

variable [Algebra L U] [IsScalarTower ℂ L U] [DifferentialAlgebra L U]

omit [Algebra K U] [Algebra ℂ U] [IsScalarTower ℂ K U] [DifferentialAlgebra K U]
  [IsScalarTower ℂ L U] in
private theorem iterated_emb (p : ℂ⟦X⟧) (k : ℕ) :
    Differential.deriv^[k] (algebraMap L U (emb p)) =
      algebraMap L U (emb ((PowerSeries.derivative ℂ)^[k] p)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,deriv_algebraMap,
      Function.iterate_succ_apply']
    exact congrArg (algebraMap L U) (deriv_emb _)

theorem Frame.rank_one_at_place (f : Label) (B : Frame f.order U)
    (he : B.D = connection (SeedMixture.least f)) {z : ℂ} (hz : z ≠ 0)
    (hp : ∀ a : K, algebraMap K U a = algebraMap L U (place z a))
    (τ : automorphisms U) (hfix : ∀ a : L, τ.val (algebraMap L U a) = algebraMap L U a)
    (hmove : ∃ i j, τ.val (B.matrix i j) ≠ B.matrix i j) :
    RankOneElement (B.linearAction τ) := by
  obtain ⟨y,hy,hs⟩ := manyTaylor_label f z hz
  have hn : 0 < f.order := lt_of_le_of_lt (Nat.zero_le _) f.homogeneous_lt_order
  apply variation_of_rank B τ hmove
  let ι := (IsScalarTower.toAlgHom ℂ L U).comp localInclusion
  refine le_trans (B.rank_of_fixed (SeedMixture.least f) he hn τ
    (fun i => algebraMap L U (emb (y i))) ?_ ?_ (fun _ => hfix _)) (by omega)
  · exact hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.mpr
      ((algebraMap L U).injective.comp emb_injective))
  · intro i R hR
    have h : ∑ j, place z (R j) * emb ((PowerSeries.derivative ℂ)^[j.val] (y i)) = 0 :=
      hs i R hR
    simp_rw [iterated_emb,hp,← map_mul,← map_sum,h,map_zero]

end
end BinomialPowerSums.SeedGalois
