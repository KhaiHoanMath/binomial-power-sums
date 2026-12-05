import BinomialPowerSums.MinimalDifferentialModule
import BinomialPowerSums.CanonicalLaurentPeriods

/-! # Basis of the Laurent differential module

The leading coefficient of the least equation is one. Hence its last
derivative lies in the span of the preceding ones. The Leibniz rule makes
that span stable under Laurent differentiation, so it contains every jet.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation HarmonicPeriods CentralBinomialGeometry RelativePeriodAlgebra
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
noncomputable section

private theorem deriv_laurentJet (f : Series) (n : ℕ) :
    expansionConnection.deriv (laurentJet f n) = laurentJet f (n+1) := by
  rw [laurentJet, laurentJet, Function.iterate_succ_apply']
  exact expansionDerivative_ofPowerSeries _

private theorem monic_last_mem_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {μ : ℕ} (v : ℕ → V) (a : Fin (μ+1) → K)
    (ha : a (Fin.last μ) = 1) (hz : ∑ i, a i • v i.val = 0) :
    v μ ∈ Submodule.span K (Set.range (fun i : Fin μ ↦ v i.val)) := by
  rw [Fin.sum_univ_castSucc,ha,one_smul] at hz
  rw [show v μ = -(∑ i : Fin μ, a i.castSucc • v i.val) from eq_neg_of_add_eq_zero_right hz]
  exact Submodule.neg_mem _ <| Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- The first jets, up to but excluding the least order, span the full
Laurent differential module. This includes the empty span for order zero. -/
theorem span_jets_eq_range_of_least {μ : ℕ} {f : Series}
    (hμ : IsLeast {k | HasRationalOrderAtMost k f} μ) :
    Submodule.span (RatFunc ℚ) (Set.range (fun i : Fin μ ↦ laurentJet f i.val)) =
      (formalJetMap f).range := by
  let S := Submodule.span (RatFunc ℚ) (Set.range (fun i : Fin μ ↦ laurentJet f i.val))
  have hgen (i : Fin μ) : laurentJet f i.val ∈ S := Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨a, ⟨ha,hrel⟩, _⟩ := existsUnique_monic_of_least hμ
  have hlast : laurentJet f μ ∈ S := monic_last_mem_span (laurentJet f) a ha hrel
  have upto (n : ℕ) (hn : n ≤ μ) : laurentJet f n ∈ S := by
    rcases hn.lt_or_eq with hlt | rfl
    · exact hgen ⟨n,hlt⟩
    · exact hlast
  have hstable : expansionConnection.Stable S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      rw [deriv_laurentJet]
      exact upto _ i.isLt
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul c x hx hd =>
      rw [expansionConnection.leibniz]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem c hd)
  have hall (n : ℕ) : laurentJet f n ∈ S := by
    induction n with
    | zero => exact upto 0 (Nat.zero_le _)
    | succ n ih => rw [← deriv_laurentJet]; exact hstable _ ih
  rw [formalJetMap, Finsupp.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.val,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hall n

/-- The ordered basis consisting of the derivatives strictly below the
least differential order. -/
def minimalDerivativeBasis {μ : ℕ} {f : Series}
    (hμ : IsLeast {k | HasRationalOrderAtMost k f} μ) :
    Module.Basis (Fin μ) (RatFunc ℚ) (formalJetMap f).range :=
  (Module.Basis.span (independent_jets_of_least hμ)).map
    (LinearEquiv.ofEq _ _ (span_jets_eq_range_of_least hμ))

@[simp] theorem minimalDerivativeBasis_apply {μ : ℕ} {f : Series}
    (hμ : IsLeast {k | HasRationalOrderAtMost k f} μ) (i : Fin μ) :
    ((minimalDerivativeBasis hμ i : (formalJetMap f).range) : LaurentSeries ℚ) =
      laurentJet f i.val := by
  exact Module.Basis.coe_span_apply (independent_jets_of_least hμ) i

/-- The rational rank of the formal period module equals its least
differential order. -/
theorem finrank_formalJetMap_range_of_least {μ : ℕ} {f : Series}
    (hμ : IsLeast {k | HasRationalOrderAtMost k f} μ) :
    Module.finrank (RatFunc ℚ) (formalJetMap f).range = μ := by
  rw [Module.finrank_eq_card_basis (minimalDerivativeBasis hμ), Fintype.card_fin]

end
end BinomialPowerSums.DifferentialBound
