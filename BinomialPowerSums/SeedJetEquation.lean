import BinomialPowerSums.InhomogeneousConsequences
import BinomialPowerSums.CompanionJetsRepresentatives
import BinomialPowerSums.TensorChainsDescent

/-! # A common inhomogeneous equation on the companion jets

For either family the same monic operator works on every nonzero
rational solution germ of the minimal recurrence, with arbitrary finite
changes to its representative. Only the rational right hand side can
depend on the representative. Its order is bounded by Theorem 9.1.
-/

namespace BinomialPowerSums.CompanionJets

open PowerSeries Filter DifferentialEquation DifferentialBound FactorCriterion OreProduct
open AperySpace Companions
open scoped LaurentSeries RatFunc

noncomputable section

private def primary : Label → Series
  | .ordinary s => mk fun n ↦ (ordinary (s+3) n : ℚ)
  | .alternating s => mk fun n ↦ (alternating (s+3) n : ℚ)

private theorem primary_order (f : Label) :
    HasRationalOrderAtMost f.order (primary f) := by
  cases f with
  | ordinary s => exact TensorChains.ordinary_order_upper (s+3) (by omega)
  | alternating s => exact TensorChains.alternating_order_upper (s+3) (by omega)

private theorem primary_transfer (f : Label) (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ f.solutions) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RationalOutputTransfer (primary f) (mk u) := by
  have hm : HasLeastRecurrenceOrder f.source f.width := by
    cases f with
    | ordinary s => exact ordinary_least_order (s+3) (by omega)
    | alternating s => exact alternating_least_order (r := s+3) (by omega)
  obtain ⟨P,_,hd,N,h⟩ := hm.1
  let Q := ofPolynomial f.width P
  have hl : Q (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q f.source := (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N,h⟩)
  have ha := (mem_rationalSolutions Q u).mp (by rw [f.solution_space Q hl hf]; exact hu)
  cases f with
  | ordinary s =>
    exact ordinary_rationalOutput_transfer (r := s+3) (by omega) Q hl hm hf u ha hn
  | alternating s =>
    exact alternating_rationalOutput_transfer (r := s+3) (by omega) Q hl hm hf u ha hn

/-- Linear independence of the full family of germs also covers the
index zero and the alternating cubic of width one. -/
theorem companion_not_eventually_zero (f : Label) (j : Fin f.width) :
    ¬∀ᶠ n in atTop, f.companion j n = 0 := by
  have hi : LinearIndependent ℂ (fun i : Fin f.width ↦
      ((fun n ↦ (f.companion i n : ℂ)) : Germ (atTop : Filter ℕ) ℂ)) := by
    cases f with
    | ordinary s => exact ordinaryCompanion_linearIndependent (s+2) _
    | alternating s => exact alternatingCompanion_linearIndependent (s+2)
  intro h
  apply hi.ne_zero j
  apply Germ.coe_eq.mpr
  filter_upwards [h] with n hn
  change (f.companion j n : ℂ) = 0
  rw [hn,Rat.cast_zero]

/-- A single monic differential operator, independent of any choice of
basis or of rational representatives. Its order is the least order
of the seed and need only satisfy the upper bound used here. -/
theorem common_jet_equation (f : Label) :
    ∃ m : ℕ, m ≤ f.order ∧ ∃ A : Fin (m+1) → RatFunc ℂ, A (Fin.last m) = 1 ∧
      ∀ u : ℕ → ℚ, (u : SequenceGerm) ∈ f.solutions → (¬∀ᶠ n in atTop, u n = 0) →
        ∃ b : RatFunc ℂ, ∑ i, (A i : LaurentSeries ℂ) * jet u i.val = (b : LaurentSeries ℂ) := by
  have hb := primary_order f
  have hdf : DFinite (primary f) := by
    obtain ⟨T,_,h⟩ := hb.to_polynomial
    exact ⟨T,h⟩
  obtain ⟨m,hm,A,hA,hann,_⟩ :=
    exists_monic_principal_differential_annihilator (primary f) hdf
  refine ⟨m,hm.2 hb,complexifyOperator A,?_,?_⟩
  · simp [complexifyOperator,hA]
  intro u hu hn
  obtain ⟨b,he⟩ := (primary_transfer f u hu hn m A).mpr hann
  have hc := operatorValue_complex he
  have heq : PowerSeries.map (Rat.castHom ℂ) (mk u) = mk fun n ↦ (u n : ℂ) := by
    ext n
    simp
  rw [heq] at hc
  exact ⟨_,hc⟩

/-- Every companion jet satisfies an inhomogeneous relation of order at
most the label's prescribed order, with nonvanishing highest coefficient. -/
theorem jet_equation (f : Label) (j : Fin f.width) :
    ∃ m : ℕ, m ≤ f.order ∧ ∃ A : Fin (m+1) → RatFunc ℂ, A (Fin.last m) ≠ 0 ∧
      ∃ b : RatFunc ℂ, ∑ i, (A i : LaurentSeries ℂ) * jet (f.companion j) i.val =
        (b : LaurentSeries ℂ) := by
  obtain ⟨m,hm,A,hA,h⟩ := common_jet_equation f
  exact ⟨m,hm,A,hA.trans_ne one_ne_zero,
    h _ (f.companion_mem j) (companion_not_eventually_zero f j)⟩

end
end BinomialPowerSums.CompanionJets
