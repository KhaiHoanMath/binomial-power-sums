import BinomialPowerSums.DivisorialAdaptedBasis
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! # Affine charts labeled by global boundary components

Each normal direction comes with its global component. Components not
listed on the chart restrict to the empty closed subscheme. A component
that disappears after further restriction retains its label and is
represented by a unit equation.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false

/-- An adapted chart with the global labels and actual component ideals. -/
structure ComponentChart (p : X ⟶ Spec (.of K)) (U V : Opens X)
    (D : ι → X.IdealSheafData) extends Adapted p U V where
  component : I ↪ ι
  equations : ∀ i, (D (component i)).ideal ⟨V, affine⟩ = Ideal.span {coords (normal i)}
  absent : ∀ j, j ∉ Set.range component → (D j).ideal ⟨V, affine⟩ = ⊤

namespace ComponentChart
variable {p : X ⟶ Spec (.of K)} {U V : Opens X} {D : ι → X.IdealSheafData}

/-- Distinguished refinement with unchanged global labels. -/
def restrict (C : ComponentChart p U V D) (s : Γ(X, V)) :
    ComponentChart p U (X.basicOpen s) D where
  toAdapted := C.toAdapted.restrict s
  component := C.component
  equations i := by
    refine ((D (C.component i)).map_ideal_basicOpen ⟨V, C.affine⟩ s).symm.trans ?_
    rw [C.equations, Ideal.map_span, Set.image_singleton]
    rfl
  absent j hj := by
    refine ((D j).map_ideal_basicOpen ⟨V, C.affine⟩ s).symm.trans ?_
    rw [C.absent j hj, Ideal.map_top]

end ComponentChart

/-- Component charts about each point give a basis carrying the same labels. -/
theorem componentChart_isBasis (p : X ⟶ Spec (.of K)) (U : Opens X)
    (D : ι → X.IdealSheafData)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (ComponentChart p U V D)) :
    Opens.IsBasis (Set.range (fun V : {V : Opens X // Nonempty (ComponentChart p U V D)} => V.val)) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hx => ?_
  obtain ⟨V, hxV, ⟨C⟩⟩ := h x
  obtain ⟨s, hle, hs⟩ := C.affine.exists_basicOpen_le (V := W) ⟨x, hx⟩ hxV
  exact ⟨X.basicOpen s, ⟨⟨_, ⟨C.restrict s⟩⟩, rfl⟩, hs, hle⟩

end
end BinomialPowerSums.DivisorialLog
