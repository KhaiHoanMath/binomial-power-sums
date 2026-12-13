import BinomialPowerSums.DivisorialAdaptedBasis
import BinomialPowerSums.DivisorialFiniteFiltration

/-! # The finite filtration on a quasi-compact scheme

Quasi-compactness gives a uniform bound on the cotangent ranks of a
finite cover. All distinguished refinements retain that bound and
together form a basis of the scheme.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [CompactSpace X]
variable (p : X ⟶ Spec (.of K)) (U : Opens X)
variable (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))
set_option backward.isDefEq.respectTransparency false
include h

/-- The full logarithmic complex on a quasi-compact scheme with adapted
charts is already obtained at a finite weight. -/
theorem exists_weightToLog_isIso : ∃ d : ℕ, ∀ w ≥ d, IsIso (weightToLog p U w) := by
  classical
  choose V hV hC using h
  let C := fun x => Classical.choice (hC x)
  have cov : Set.univ ⊆ ⋃ x : X, (V x).1 :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hV x⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x).1)
    (fun x => (V x).isOpen) cov
  let d := T.sup fun x => (C x).dim
  let B := {W : Opens X // ∃ D : Adapted p U W, D.dim ≤ d}
  have hb : Opens.IsBasis (Set.range (fun i : B => i.val)) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    obtain ⟨y, hy, hxV⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    obtain ⟨s, hle, hs⟩ := (C y).affine.exists_basicOpen_le (V := W) ⟨x, hx⟩ hxV
    have hd : (C y).dim ≤ d := Finset.le_sup (f := fun z => (C z).dim) hy
    exact ⟨X.basicOpen s, ⟨⟨_, (C y).restrict s, hd⟩, rfl⟩, hs, hle⟩
  refine ⟨d, fun w hw => weightToLog_isIso_of_basis (fun i : B => i.val) hb
    (fun i => i.property.choose) (fun i => i.property.choose_spec.trans hw)⟩

/-- In particular all the transition maps beyond a single weight are
isomorphisms of complexes. -/
theorem eventually_transition_isIso :
    ∃ d : ℕ, ∀ v ≥ d, ∀ w, ∀ h : v ≤ w, IsIso (transition p U h) := by
  obtain ⟨d, hd⟩ := exists_weightToLog_isIso p U h
  refine ⟨d, fun v hv w hvw => ?_⟩
  have := hd w (hv.trans hvw)
  apply (isIso_comp_right_iff _ (weightToLog p U w)).mp
  rw [transition_weightToLog]
  exact hd v hv

end
end BinomialPowerSums.DivisorialLog
