import BinomialPowerSums.QuarticFifthSpans
import BinomialPowerSums.FifthDerivativeSeparation

/-!
# Quartic and fifth-power mixtures

Only the sums are observed. Each projection contributes the degree
of its own germ span, even for a single row or dependent lists.
-/

namespace BinomialPowerSums.QuarticFifthSpans

open CompanionJets Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "F5" => Label.solutions (Label.ordinary 2)

local notation "Q" => jetField QuarticJet.labels

local instance mixtureAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

/-- The two ranks refer to separate projections of the input. -/
def degree {ι κ : Type*} (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) :=
  spanDegree U + 4*germRank W

theorem degree_eq_ranks {ι κ : Type*} [Fintype ι] (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    degree U W = (3*germRank U - if (seed : SequenceGerm) ∈ germSpan U then 1 else 0)
      + 4*germRank W := by
  rw [degree,spanDegree_eq_rank_formula U hU]

/-- Rational fifth-power coordinates that are independent over the full
quartic field. The four consecutive derivatives may start at any level. -/
theorem fifth_coordinates_over {ι : Type*} [Fintype ι]
    (W : ι → ℕ → ℚ) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) (k : Fin (germRank W) → ℕ) :
    ∃ x : Fin (4*germRank W) → L, AlgebraicIndependent Q x ∧
      IntermediateField.adjoin K (range x) = field W := by
  obtain ⟨Y,hY,hi,hs⟩ := FifthPartialRepresentatives.exists_independent_spanning_family W hW
  let e : Fin (4*germRank W) ≃ Fin (germRank W) × Fin 4 :=
    (finCongr (Nat.mul_comm 4 (germRank W))).trans finProdFinEquiv.symm
  let y := fun p : Fin (germRank W) × Fin 4 => jet (Y p.1) (k p.1+p.2.val)
  have hx : AlgebraicIndependent Q (y ∘ e) :=
    (shifted_over_quartic Y hY hi k).comp e e.injective
  refine ⟨y ∘ e,hx,?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ]
  exact (FifthPartialRepresentatives.shifted_jets_generate Y hY hi k).trans
    (field_eq_of_germSpan_eq Y W hs)

theorem compositum_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V)
    (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    HasCoordinates (field U ⊔ field W) (degree U W) := by
  obtain ⟨x,hx,hxgen⟩ := family_coordinates U hU
  obtain ⟨y,hy,hygen⟩ := fifth_coordinates_over W hW 0
  have hm (i : Fin (spanDegree U)) : x i ∈ Q := by
    apply family_field_le_full U hU
    rw [← hxgen]
    exact IntermediateField.subset_adjoin K _ (mem_range_self i)
  rw [sup_comm]
  exact coordinates_union_of_relative (R := K) (A := L) Q (field U) (field W)
    x y hx hy hm hxgen hygen

theorem separate_fields {ι : Type*} (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    field (U+W) = field U ⊔ field W :=
  FifthDerivativeSeparation.field_of_sums U W (fun i => ⟨.ordinary 1,by decide,hU i⟩) hW

theorem mixture_coordinates {ι : Type*} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    HasCoordinates (field (U+W)) (degree U W) := by
  rw [separate_fields U W hU hW]
  exact compositum_coordinates U W hU hW

theorem mixture_trdeg {ι : Type*} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    Algebra.trdeg K (field (U+W)) = degree U W :=
  (mixture_coordinates U W hU hW).trdeg

local instance mixtureFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

theorem mixture_rational {ι : Type*} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5) :
    Nonempty (FractionRing (MvPolynomial (Fin (degree U W)) K) ≃ₐ[K] field (U+W)) :=
  (mixture_coordinates U W hU hW).rational

end
end BinomialPowerSums.QuarticFifthSpans
