import BinomialPowerSums.JetExtensionFranel

/-!
# Twenty-three simultaneous initial derivatives

Start with the quartic and fifth augmented systems, separate the two
cubic homogeneous fields, then adjoin the two primitives for the
secondary cubic solution. This proves joint algebraic independence
of all prescribed derivatives for the four labels in the original
Laurent field.
-/

namespace BinomialPowerSums.JetExtension

open FifthComplex SeedJordan SeedGalois Companions CompanionJets
open QuarticFifthAugmentedRelative
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 20000

local instance completeCharL : CharZero L := charZero_of_injective_algebraMap
  (algebraMap ℂ L).injective
local instance completeDiffL : Differential L := ⟨laurentD⟩

def earlier : Set L := ((Set.range quarticLaurentTuple ∪ Set.range cubic) ∪
  Set.range dixon) ∪ Set.range positive

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem all_earlier_controlled : Controlled fifthSigned (signedSeries '' earlier) := by
  have h : Covered fifthSigned (signedSeries '' (Set.range quarticLaurentTuple ∪
      Set.range cubic)) := by
    apply Covered.onCover
    apply Covered.ordinary
    rw [← Set.range_comp]
    exact quartic_covered
  have h' := h.signed.controlled
  exact h'.franel signedSeries (fun x => (signedLaurent_derivative x).symm)
    signed_constant (Or.inl (Or.inr (Set.mem_range_self _)))

abbrev fifth (p : Fin 3 × Fin 4) : L := jet (ordinaryCompanion 5 p.1.val) p.2.val

/-- Any independent coordinates from the two cubic families and quartic
block remain independent together with all twelve fifth jets. -/
theorem with_fifth {ι : Type} (X : ι → L) (hX : AlgebraicIndependent K X)
    (hx : ∀ i, X i ∈ earlier) :
    AlgebraicIndependent K (Sum.elim fifth X) := by
  apply AlgebraicIndependent.of_comp signedSeries
  have hh := all_earlier_controlled.independent (signedSeries ∘ X)
    (hX.map' (f := signedSeries) signedSeries.injective)
    (fun i => Set.mem_image_of_mem signedSeries (hx i))
  convert hh using 1
  case e'_6 => rfl
  funext i
  cases i with
  | inl p =>
    change signedLaurent (fifth p) =
      pull ((FifthCompanionJets.allTuple p : FifthCompanionField.Extension) : E)
    rw [FifthCompanionJets.allTuple_coe]
    exact (pull_coefficient _).symm
  | inr i => rfl

end

abbrev earlierJets (p : JetIndex QuarticJet.triple) : L :=
  (jetTuple QuarticJet.triple p).val

theorem earlierJets_mem (p : JetIndex QuarticJet.triple) : earlierJets p ∈ earlier := by
  obtain ⟨⟨⟨l,hl⟩,i⟩,k⟩ := p
  rcases show l = .ordinary 0 ∨ l = .ordinary 1 ∨ l = .alternating 0 from hl with rfl|rfl|rfl
  · change Fin 2 at i
    fin_cases i
    · exact Or.inl (Or.inl (Or.inr ⟨k.val,rfl⟩))
    · exact Or.inr ⟨k.val,rfl⟩
  · change Fin 2 at i
    fin_cases i
    · have h : k.val < (Label.ordinary 1).depth ⟨0,by decide⟩ := k.isLt
      rw [show (Label.ordinary 1).depth ⟨0,by decide⟩ = 2 by decide] at h
      exact Or.inl (Or.inl (Or.inl ⟨.inl ⟨k.val,h⟩,rfl⟩))
    · have h : k.val < (Label.ordinary 1).depth ⟨1,by decide⟩ := k.isLt
      rw [show (Label.ordinary 1).depth ⟨1,by decide⟩ = 3 by decide] at h
      exact Or.inl (Or.inl (Or.inl ⟨.inr ⟨k.val,h⟩,rfl⟩))
  · change Fin 1 at i
    fin_cases i
    exact Or.inl (Or.inr ⟨k.val,rfl⟩)

abbrev CompleteIndex := (Fin 3 × Fin 4) ⊕ JetIndex QuarticJet.triple

def complete : CompleteIndex → L := Sum.elim fifth earlierJets

local instance completeJetsAlgebra (s : Set Label) : Algebra K (jetField s) :=
  (jetField s).toSubalgebra.algebra

/-- The twelve fifth jets and the eleven earlier jets are independent
as a single tuple, with the original rational parameter as base. -/
theorem twenty_three_independent : AlgebraicIndependent K complete := by
  have hi := QuarticJet.Triple.eleven_jet_basis.1.1
  have h' := hi.map' (f := (jetField QuarticJet.triple).val)
    (jetField QuarticJet.triple).val.injective
  exact with_fifth earlierJets h' earlierJets_mem

end
end BinomialPowerSums.JetExtension
