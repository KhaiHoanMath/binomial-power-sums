import BinomialPowerSums.CompanionBlocksRotatingAll
import BinomialPowerSums.InfiniteCompanionGermFields

/-!
# Rational value fields for the simultaneous infinite mixed families

Every finite family of rational linear combinations of the mixed
canonical sequences, with arbitrary changes in finite prefixes, has
a pure transcendence basis of size equal to its rational germ rank.
Both inclusion and equality of fields reduce to the corresponding
linear questions on germ spans.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Germs

open CompanionJets Companions RationalGermDerivativeFields MixedCompanionGermFields
open SignedExtension
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance valueFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

local instance valueFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

variable {σ : Type*} {τ : Type}
    (P Q : ℕ → ℕ) (r d : σ → ℕ) (e j : ℕ → ℕ) (S T J : τ → ℕ)

/-- The varying pairs of both signs, individual ordinary rows, signed
batches, and the entire collection of labeled seeds. -/
def canonical :
    (((τ × Fin 2) ⊕ (ℕ ⊕ ((ℕ × Bool) ⊕ σ))) ⊕ Label) → ℕ → ℚ :=
  Sum.elim (Sum.elim
    (fun z => alternatingCompanion (![S z.1,T z.1] z.2+4) (J z.1))
    (Sum.elim (fun i => alternatingCompanion (e i) (j i))
      (Sum.elim (fun z => ordinaryCompanion (if z.2 then P z.1 else Q z.1) (z.1+1))
        (fun i => ordinaryCompanion (r i) (d i)))))
    (fun f => f.companion f.seedIndex)

def jointSpace : Submodule ℚ SequenceGerm :=
  germSpan (canonical P Q r d e j S T J)

variable (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)
    (b : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i) (hinjJ : Function.Injective J)
    (hw : ∀ i,J i < (S i+4)/2)

include hP hPQ hr hinj hne hd hc hb hfirst he hgap hj hje hk hjk hst hJ hinjJ hw

theorem canonical_independent :
    AlgebraicIndependent K (fun i => series (canonical P Q r d e j S T J i)) := by
  convert Mixed.batches_with_pairs_and_all_seeds P Q hP hPQ r d hr hinj hne hd hc
    b e j hb hfirst he hgap hj hje k hk hjk S T J hst hJ hinjJ hw using 1
  funext i
  rcases i with (z | (i | (z | i))) | f <;> rfl

/-- Exact dependence criterion for arbitrary finite mixtures in the
infinite joint span, including changes to arbitrary finite prefixes. -/
theorem algebraicIndependent_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    AlgebraicIndependent K (fun i => series (U i)) ↔
      LinearIndependent ℚ (fun i => (U i : SequenceGerm)) :=
  MixedCompanionGermFields.Infinite.series_independent_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (valueField U) (germRank U) :=
  MixedCompanionGermFields.Infinite.family_coordinates (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    Algebra.trdeg K (valueField U) = germRank U :=
  MixedCompanionGermFields.Infinite.family_trdeg (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem rational {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U)) K) ≃ₐ[K] valueField U) :=
  MixedCompanionGermFields.Infinite.family_rational (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU

theorem membership_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    series u ∈ valueField U ↔ (u : SequenceGerm) ∈ germSpan U :=
  MixedCompanionGermFields.Infinite.series_mem_valueField_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U hU u hu

theorem field_inclusion_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    valueField U ≤ valueField V ↔ germSpan U ≤ germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_le_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U V hU hV

theorem field_equality_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace P Q r d e j S T J) :
    valueField U = valueField V ↔ germSpan U = germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_eq_iff (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U V hU hV

theorem relative_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace P Q r d e j S T J)
    (h : germSpan U ≤ germSpan V) :
    Algebra.trdeg (valueField U)
      (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V h)) =
      ↑(germRank V-germRank U) :=
  MixedCompanionGermFields.Infinite.relative_trdeg (canonical P Q r d e j S T J)
    (canonical_independent P Q r d e j S T J hP hPQ hr hinj hne hd hc b hb hfirst he hgap
      hj hje k hk hjk hst hJ hinjJ hw) U V hU hV h

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Germs
