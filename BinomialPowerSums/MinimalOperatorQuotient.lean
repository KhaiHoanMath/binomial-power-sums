import BinomialPowerSums.DifferentialRightFactors
import BinomialPowerSums.MinimalDerivativeBasis

/-! # The differential module of the minimal scalar operator

Let D be the rational differential operators, written with coefficients on
the left. For a least-order annihilator L of f, evaluation sends the class
of P modulo D L to P f. This identifies the quotient connection induced by
left differentiation with Laurent differentiation on the derivative span.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation HarmonicPeriods PeriodSubquotient RelativePeriodAlgebra
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
noncomputable section

local notation "K" => RatFunc ℚ
local notation "Op" => ℕ →₀ RatFunc ℚ

/-- Left differentiation preserves the space of left multiples of any operator. -/
theorem differentialRightProduct_range_stable (L : Op) :
    operatorConnection.Stable (differentialRightProduct L).range := by
  change operatorConnection.Stable (classJetMap operatorConnection L).range
  rw [classJetMap_range]
  exact fun _ hx ↦ operatorConnection.cyclic_stable L hx

/-- The left differential module D/DL, with the connection induced by ∂P. -/
def scalarOperatorConnection (L : Op) : Connection K (Op ⧸ (differentialRightProduct L).range) :=
  operatorConnection.quotient _ (differentialRightProduct_range_stable L)

section LeastOrder

variable {μ : ℕ} {f : Series} (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ)
  {L : Fin (μ + 1) → K} (hL : RationalOperatorAnnihilates L f) (hl : L (Fin.last μ) ≠ 0)

/-- Evaluation of operator classes in the actual Laurent field. -/
def minimalOperatorEquiv :
    (Op ⧸ (differentialRightProduct (differentialCoefficients L)).range) ≃ₗ[K]
      (formalJetMap f).range :=
  (Submodule.quotEquivOfEq _ _ (ker_formalJetMap_eq_differentialRightProduct_range hμ hL hl).symm).trans
    (formalJetMap f).quotKerEquivRange

@[simp] theorem minimalOperatorEquiv_mk (P : Op) :
    minimalOperatorEquiv hμ hL hl (Submodule.Quotient.mk P) = (formalJetMap f).rangeRestrict P := by
  rw [minimalOperatorEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- The quotient has its own connection, induced by left multiplication by ∂.
The comparison intertwines that connection with the actual Laurent derivative. -/
theorem minimalOperatorEquiv_horizontal :
    (scalarOperatorConnection (differentialCoefficients L)).Horizontal
      (formalDerivativeConnection f) (minimalOperatorEquiv hμ hL hl).toLinearMap := by
  intro x
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change minimalOperatorEquiv hμ hL hl (Submodule.Quotient.mk (operatorConnection.deriv P)) =
    (formalDerivativeConnection f).deriv (minimalOperatorEquiv hμ hL hl (Submodule.Quotient.mk P))
  rw [minimalOperatorEquiv_mk, minimalOperatorEquiv_mk]
  exact Subtype.ext (formalJetMap_horizontal f P).symm

include hμ hL hl

/-- The quotient by the minimal scalar equation has rank equal to its order. -/
theorem finrank_minimalOperatorQuotient :
    Module.finrank K (Op ⧸ (differentialRightProduct (differentialCoefficients L)).range) = μ :=
  (minimalOperatorEquiv hμ hL hl).finrank_eq.trans (finrank_formalJetMap_range_of_least hμ)

/-- An affine period comparison presents the differential module of the
least scalar operator itself. On the cohomology class obtained by applying
an operator P, the period map takes the value of P modulo the left ideal. -/
theorem minimalOperator_period_quotient {V : Type*} [AddCommGroup V] [Module K V]
    {D : Connection K V} {v : V} (H : HasLaurentJetQuotient D v f) :
    ∃ π : D.cyclic v →ₗ[K] (Op ⧸ (differentialRightProduct (differentialCoefficients L)).range),
      Function.Surjective π ∧
      (D.restrictCyclic v).Horizontal (scalarOperatorConnection (differentialCoefficients L)) π ∧
      ∀ P, π ⟨classJetMap D v P, classJetMap_range D v ▸ ⟨P, rfl⟩⟩ = Submodule.Quotient.mk P := by
  obtain ⟨ρ, hsur, hrep, hhor⟩ := H
  let e := minimalOperatorEquiv hμ hL hl
  refine ⟨e.symm.toLinearMap.comp ρ, e.symm.surjective.comp hsur, ?_, ?_⟩
  · intro x
    apply e.injective
    change e (e.symm (ρ ((D.restrictCyclic v).deriv x))) =
      e ((scalarOperatorConnection _).deriv (e.symm (ρ x)))
    rw [e.apply_symm_apply, hhor]
    exact ((minimalOperatorEquiv_horizontal hμ hL hl (e.symm (ρ x))).trans
      (congrArg _ (e.apply_symm_apply _))).symm
  · intro P
    apply e.injective
    change e (e.symm (ρ _)) = e (Submodule.Quotient.mk P)
    rw [e.apply_symm_apply, hrep]
    exact (minimalOperatorEquiv_mk hμ hL hl P).symm

end LeastOrder
end
end BinomialPowerSums.DifferentialBound
