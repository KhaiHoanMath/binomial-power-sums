import BinomialPowerSums.FifthComplexModule

/-!
# The actual complex derivative span of the fifth-power seed

The coordinate extension of the rational minimal module identifies with
the full span of the actual derivatives. In particular, simplicity is
proved for that concrete subspace of complex Laurent series.
-/

namespace BinomialPowerSums.FifthComplex

open PeriodSubquotient RelativePeriodAlgebra CompanionJets PrimeJet
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

theorem topFunctional_solution : connection.IsSolution topFunctional :=
  Connection.extend_solution FifthFrobenius.Full.connection rationalBasis
    (FifthFrobenius.Full.basisFunctionals_solution 3)

/-- Evaluation on the seed jets commutes with ordinary differentiation. -/
theorem seedMap_horizontal (a : Module) :
    laurentD (seedMap a) = seedMap (connection.deriv a) := by
  have h := topFunctional_solution a
  change QuarticJet.Frobenius.logDerivative (topFunctional a) =
    topFunctional (connection.deriv a) at h
  rw [topFunctional_value,topFunctional_value,Derivation.leibniz] at h
  have h6 : QuarticJet.Frobenius.logDerivative (6 : E) = 0 :=
    Derivation.map_natCast _ 6
  rw [h6,smul_zero,add_zero] at h
  have hd : QuarticJet.Frobenius.logDerivative
      (QuarticJet.Frobenius.coefficient (seedMap a)) =
      QuarticJet.Frobenius.coefficient (laurentD (seedMap a)) :=
    FormalLog.derivative_coefficient L QuarticJet.x⁻¹ (seedMap a)
  rw [hd,smul_eq_mul] at h
  apply QuarticJet.Frobenius.coefficient.injective
  apply mul_left_cancel₀ (by norm_num : (6 : E) ≠ 0)
  exact h

@[simp] theorem seedMap_single (i : Fin 4) :
    seedMap (Pi.single i 1) = complexJet i.val := by
  simp [seedMap,Pi.single_apply,Algebra.smul_def]

theorem complexJet_succ (n : ℕ) : laurentD (complexJet n) = complexJet (n+1) := by
  rw [complexJet,deriv_emb,complexJet,Function.iterate_succ_apply']

/-- Every ordinary derivative of the actual complex fifth-power seed. -/
def derivativeSpan : Submodule K L := Submodule.span K (Set.range complexJet)

theorem seedMap_range : seedMap.range = derivativeSpan := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change (∑ i, a i • complexJet i.val) ∈ derivativeSpan
    apply Submodule.sum_mem
    intro i _
    exact derivativeSpan.smul_mem _ (Submodule.subset_span ⟨i.val,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact ⟨Pi.single 0 1,seedMap_single 0⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨connection.deriv a,?_⟩
      rw [← seedMap_horizontal,ha,complexJet_succ]

/-- An isomorphism onto the actual derivative span, with no extra vectors. -/
def seedEquiv : Module ≃ₗ[K] derivativeSpan :=
  (LinearEquiv.ofInjective seedMap seedMap_injective).trans
    (LinearEquiv.ofEq _ _ seedMap_range)

@[simp] theorem seedEquiv_coe (a : Module) : (seedEquiv a : L) = seedMap a := rfl

theorem derivativeSpan_rank : _root_.Module.finrank K derivativeSpan = 4 := by
  rw [← LinearEquiv.finrank_eq seedEquiv]
  exact rank_four

theorem derivativeSpan_stable {f : L} (hf : f ∈ derivativeSpan) :
    laurentD f ∈ derivativeSpan := by
  rw [← seedMap_range] at hf ⊢
  obtain ⟨a,rfl⟩ := hf
  exact ⟨connection.deriv a,(seedMap_horizontal a).symm⟩

/-- The actual complex derivative span has no proper nonzero
subspace stable under ordinary differentiation. -/
theorem derivativeSpan_simple (S : Submodule K L) (hS : S ≤ derivativeSpan)
    (hD : ∀ f ∈ S, laurentD f ∈ S) : S = ⊥ ∨ S = derivativeSpan := by
  have hstable : connection.Stable (S.comap seedMap) := by
    intro a ha
    change seedMap (connection.deriv a) ∈ S
    rw [← seedMap_horizontal]
    exact hD (seedMap a) ha
  rcases simple.2 (S.comap seedMap) hstable with hz | ht
  · left
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    have hr : f ∈ seedMap.range := by rw [seedMap_range]; exact hS hf
    obtain ⟨a,rfl⟩ := hr
    have ha : a ∈ S.comap seedMap := hf
    rw [hz,Submodule.mem_bot] at ha
    rw [ha,map_zero]
  · right
    apply le_antisymm hS
    intro f hf
    rw [← seedMap_range] at hf
    obtain ⟨a,rfl⟩ := hf
    have ha : a ∈ S.comap seedMap := by rw [ht]; trivial
    exact ha

end
end BinomialPowerSums.FifthComplex
