import BinomialPowerSums.JetAffineSingletonMixedTower
import BinomialPowerSums.JetAffineSingletonCases
import BinomialPowerSums.JetAffineSingletonSmall
import BinomialPowerSums.JetExtensionPrescribed

/-!
# Applications to ordinary and alternating powers, and to mixed observations

The bound on the label index in the first statement is a bound on the
exponent minus three. In the final statements the four labels F₃, F₄,
F₅, T₃ may occur simultaneously, with any subcollection allowed.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm

attribute [local instance] tailsBase tailsModule tailsTower

open SeedGalois

theorem ordinary_range {s : ℕ} (hs : s ≤ 6) : (Label.ordinary s).classicalImage := by
  rcases lt_or_ge s 3 with h|h
  · interval_cases s
    · exact ordinary_three_image
    · exact ordinary_four_image
    · exact ordinary_five_image
  exact ordinary_classical_six_to_nine (r:=s+3) (by omega) (by omega)

theorem alternating_range {s : ℕ} (hs : s ≤ 7) : (Label.alternating s).classicalImage := by
  rcases eq_or_ne s 0 with rfl|h
  · exact alternating_three_image
  exact alternating_classical_four_to_ten (r:=s+3) (by omega) (by omega)

theorem ordinary_rank {I : Type} [Fintype I] {s : ℕ} (hs : s ≤ 6)
    (u : I → ℕ → ℚ) (hu : ∀ i, (u i : SequenceGerm) ∈ (Label.ordinary s).solutions) :
    Algebra.trdeg K (field u) = ↑(degree (Label.ordinary s) u) :=
  rank_formula _ _ hu (ordinary_range hs)

theorem alternating_rank {I : Type} [Fintype I] {s : ℕ} (hs : s ≤ 7)
    (u : I → ℕ → ℚ) (hu : ∀ i, (u i : SequenceGerm) ∈ (Label.alternating s).solutions) :
    Algebra.trdeg K (field u) = ↑(degree (Label.alternating s) u) :=
  rank_formula _ _ hu (alternating_range hs)

variable {t : Set Label} [Fintype t] (ht : t ⊆ JetExtension.labels) {I : Type}
    (u : t → I → ℕ → ℚ)
    (hu : ∀ f i, (u f i : SequenceGerm) ∈ f.val.solutions)
    (ord : I → ℕ) (hi : Function.Injective ord)

include ht

omit [Fintype t] in
theorem four_images (f : t) : f.val.classicalImage := by
  obtain ⟨f,hf⟩ := f
  rcases show f = .ordinary 2 ∨ f = .ordinary 0 ∨ f = .ordinary 1 ∨ f = .alternating 0
      from ht hf with rfl|rfl|rfl|rfl
  · exact ordinary_five_image
  · exact ordinary_three_image
  · exact ordinary_four_image
  · exact alternating_three_image

include hu

theorem four_rank [Fintype I] :
    Algebra.trdeg K (field (observation u)) = ↑(projectionDegree u) :=
  mixed_rank u hu (four_images ht) (JetExtension.prescribed_independent ht)

include hi

theorem four_increments (s : I → ℕ) :
    Increments K (tail (observation u) s) ord (mixedLength u ord) :=
  shifted_mixed_increments u hu (four_images ht) (JetExtension.prescribed_independent ht)
    ord hi s

theorem four_basis (s : I → ℕ) :
    IsTranscendenceBasis K (initialTuple K (tail (observation u) s) (mixedLength u ord)) :=
  mixed_basis u hu (four_images ht) (JetExtension.prescribed_independent ht)
    ord hi s

end GermJets

end
end BinomialPowerSums.CompanionJets
