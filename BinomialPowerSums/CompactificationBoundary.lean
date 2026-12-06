import BinomialPowerSums.RelativeFaceProjectiveAmbient
import Mathlib.Topology.GDelta.Basic

/-! # The reduced boundary of a dense open immersion

The complement of the reduced total transform is the inverse image of the
original open. If a modification is an isomorphism there, this identifies
its boundary complement with the original scheme.
-/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData
noncomputable section
variable {U X Y : Scheme} (j : U ⟶ X) [IsOpenImmersion j]

def boundaryIdeal : X.IdealSheafData := vanishingIdeal j.opensRange.compl

theorem support_boundaryIdeal : ((boundaryIdeal j).support : Set X) = (Set.range j)ᶜ := by
  rw [boundaryIdeal, coe_support_vanishingIdeal]
  rfl

theorem nowhereDense_boundary [IsDominant j] : IsNowhereDense ((boundaryIdeal j).support : Set X) := by
  rw [support_boundaryIdeal]
  exact (isClosed_isNowhereDense_iff_compl.mpr (by
    rw [compl_compl]
    exact ⟨IsOpenImmersion.isOpen_range j, j.denseRange⟩)).2

lemma disjoint_boundary_open : Disjoint ((boundaryIdeal j).support : Set X) (Set.range j) := by
  rw [support_boundaryIdeal]
  exact disjoint_compl_left

/-- Even after taking the radical of the inverse-image ideal, its complement
is exactly the inverse image of the original open. -/
theorem transformed_complement (p : Y ⟶ X) :
    ((boundaryIdeal j).comap p).radical.support.compl = p ⁻¹ᵁ j.opensRange := by
  rw [support_radical, support_comap]
  ext y
  change p y ∉ ((boundaryIdeal j).support : Set X) ↔ p y ∈ Set.range j
  rw [support_boundaryIdeal]
  exact not_not

/-- A modification which is an isomorphism over U recovers U on the complement
of the reduced transformed boundary. -/
def complementIso (p : Y ⟶ X) [IsIso (p ∣_ j.opensRange)] :
    (((boundaryIdeal j).comap p).radical.support.compl : Scheme) ≅ U :=
  (eqToIso (congrArg (fun V : Y.Opens ↦ (V : Scheme)) (transformed_complement j p))) ≪≫
    asIso (p ∣_ j.opensRange) ≪≫ j.isoOpensRange.symm

end
end BinomialPowerSums.BoundaryResolution
