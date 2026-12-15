import BinomialPowerSums.SeedPropagationFactors
import BinomialPowerSums.SeedPropagationScaled
import BinomialPowerSums.MinimalOperatorQuotient
import BinomialPowerSums.MiddleConstituent

/-!
# Simplicity of the Laurent derivative span from two-way propagation

Any nonzero vector of a proper differential submodule scales to a
nonzero polynomial Euler transform. This transform has differential order
at most the dimension of the submodule. A common space of logarithmic
solutions of full rank excludes such an order drop.
-/

namespace BinomialPowerSums.SeedPropagation

open PeriodSubquotient RelativePeriodAlgebra DifferentialBound DifferentialEquation
  HarmonicPeriods CentralBinomialGeometry SeedEulerTransfer SeedFactorialContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "F" => RatFunc ℚ
local notation "L" => LaurentSeries ℚ

theorem dependent_order {g : Series} {k : ℕ}
    (h : ¬ LinearIndependent F (fun j : Fin (k+1) => laurentJet g j.val)) :
    HasRationalOrderAtMost k g := by
  obtain ⟨R, hR, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  exact ⟨R, ⟨i, hi⟩, hR⟩

theorem short_stable {V : Type*} [AddCommGroup V] [Module F V] (D : Connection F V)
    {m : ℕ} (hdim : Module.finrank F V = m) (hm0 : 0 < m)
    (h : ∀ S : Submodule F V, D.Stable S → ∀ [FiniteDimensional F S],
      Module.finrank F S < m → ∀ x ∈ S, x = 0) : D.Simple := by
  have hpos := hm0.trans_eq hdim.symm
  have := Module.finite_of_finrank_pos hpos
  refine ⟨Module.nontrivial_of_finrank_pos hpos, fun S hS => ?_⟩
  by_cases ht : S = ⊤
  · exact Or.inr ht
  have hk : Module.finrank F S < m := (Submodule.finrank_lt ht).trans_eq hdim
  exact Or.inl (eq_bot_iff.mpr fun x hx => by rw [Submodule.mem_bot]; exact h S hS hk x hx)

theorem order_in_stable {f : Series} {S : Submodule F (formalJetMap f).range}
    (hS : (formalDerivativeConnection f).Stable S) [FiniteDimensional F S]
    (y : (formalJetMap f).range) (hy : y ∈ S) (g : Series)
    (he : HahnSeries.ofPowerSeries ℤ ℚ g = y.val) :
    HasRationalOrderAtMost (Module.finrank F S) g := by
  let k := Module.finrank F S
  let D := formalDerivativeConnection f
  have hs (n : ℕ) : (D.deriv^[n]) y ∈ S :=
    Set.MapsTo.iterate (s := (S : Set _)) (fun v hv => hS v hv) n hy
  let v (i : Fin (k+1)) : S := ⟨_, hs i.val⟩
  have hdep : ¬ LinearIndependent F v := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hh
    exact Nat.not_succ_le_self k hh
  let π : S →ₗ[F] L := (formalJetMap f).range.subtype.comp S.subtype
  have hv (j : Fin (k+1)) : π (v j) = laurentJet g j.val := by
    have ht (n : ℕ) : ((D.deriv^[n]) y).val = (expansionConnection.deriv^[n]) y.val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    change ((D.deriv^[j.val]) y).val = _
    rw [ht, ← he, expansionConnection_iterate_ofPowerSeries]
    rfl
  apply dependent_order
  intro hh
  exact hdep (LinearIndependent.of_comp π (by rw [show π ∘ v =
    (fun j : Fin (k+1) => laurentJet g j.val) from funext hv]; exact hh))

theorem simple_of_outputs {u : ℕ → ℚ} {m : ℕ}
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (hm0 : 0 < m)
    (hout : ∀ {d : ℕ} (P : Fin (d+1) → Polynomial ℚ) {k : ℕ}, k < m →
      HasRationalOrderAtMost k (PowerSeries.mk (outputs P u)) → outputs P u = 0) :
    (formalDerivativeConnection (PowerSeries.mk u)).Simple := by
  have hdim := finrank_formalJetMap_range_of_least hm
  apply short_stable _ hdim hm0
  intro S hS hfin hk x hx
  obtain ⟨c, hc, d, P, hp⟩ := scaled_vector hm x
  have hq := hout P hk (order_in_stable hS (c • x) (S.smul_mem c hx) _ hp)
  have hz : PowerSeries.mk (outputs P u) = 0 := by
    ext n
    simp [hq]
  rw [hz, map_zero] at hp
  exact (smul_eq_zero.mp (show c • x = 0 from Subtype.ext hp.symm)).resolve_left hc

variable {W : Submodule ℚ (LogSeries ℚ)} {u : ℕ → ℚ} {m : ℕ}

theorem ordinary_simple_of_common (h : CommonEquations (constantSeries u) W)
    (hr : Module.finrank ℚ W = m)
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (hm0 : 0 < m) : (formalDerivativeConnection (PowerSeries.mk u)).Simple := by
  apply simple_of_outputs hm hm0
  rintro d P k hk ⟨R, hn, he⟩
  obtain ⟨e, Q, hQ, hd, ht⟩ := ordinary_of_ne R hn
  have hs := (ht _).mp he
  rw [← translate_apply] at hs
  have hz := h.factor (hk.trans_eq hr.symm) Q hQ hd (translate P) hs
  rw [translate_apply, ← map_zero constantSeries, constantSeries_injective.eq_iff] at hz
  exact hz

theorem alternating_simple_of_common (h : CommonEquations (evenInput u) W)
    (hr : Module.finrank ℚ W = m)
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (hm0 : 0 < m) : (formalDerivativeConnection (PowerSeries.mk u)).Simple := by
  apply simple_of_outputs hm hm0
  rintro d P k hk ⟨R, hn, he⟩
  obtain ⟨e, Q, hQ, hd, ht⟩ := alternating_of_ne R hn
  have hs := (ht _).mp he
  have hp : applyOperator (translate (double P)) (evenInput u) = evenInput (outputs P u) := by
    rw [evenInput, translate_apply, double_outputs]
    rfl
  rw [← hp] at hs
  have hz := h.factor (hk.trans_eq hr.symm) Q hQ hd (translate (double P)) hs
  rw [hp] at hz
  have hz' := congrArg evenPullback hz
  rw [evenPullback_evenInput, map_zero, ← map_zero constantSeries, constantSeries_injective.eq_iff] at hz'
  exact hz'

/-- A horizontal linear equivalence transports simplicity without
changing the coefficient field. -/
theorem simple_of_equiv {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {D : Connection F V} {E : Connection F W}
    (e : V ≃ₗ[F] W) (he : D.Horizontal E e.toLinearMap) (h : E.Simple) : D.Simple := by
  have := h.1
  refine ⟨e.surjective.nontrivial, ?_⟩
  intro S hS
  have ht : E.Stable (S.map e.toLinearMap) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, hS x hx, he x⟩
  rcases h.2 _ ht with hb | ht'
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have h0 : e.toLinearMap x ∈ S.map e.toLinearMap := ⟨x,hx,rfl⟩
    rw [hb, Submodule.mem_bot] at h0
    rw [Submodule.mem_bot]
    exact e.injective (h0.trans (map_zero e).symm)
  · right
    apply top_unique
    intro x _
    have hx : e.toLinearMap x ∈ S.map e.toLinearMap := ht' ▸ Submodule.mem_top
    obtain ⟨y, hy, hxy⟩ := hx
    exact e.injective hxy ▸ hy

theorem minimal_operator_simple {f : Series}
    (hm : IsLeast {k | HasRationalOrderAtMost k f} m)
    (hs : (formalDerivativeConnection f).Simple)
    {R : Fin (m+1) → F} (hR : RationalOperatorAnnihilates R f) (hl : R (Fin.last m) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).Simple :=
  simple_of_equiv (minimalOperatorEquiv hm hR hl) (minimalOperatorEquiv_horizontal hm hR hl) hs

end
end BinomialPowerSums.SeedPropagation
