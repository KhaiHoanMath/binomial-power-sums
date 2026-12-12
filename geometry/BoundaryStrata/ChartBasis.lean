import BoundaryStrata.EtaleCoframe
import Hironaka.Scheme.IdealSheaf.Order.Specialization
import BinomialPowerSums.DivisorialComponentCoordinates
import BinomialPowerSums.DivisorialIntersections

/-! # A basis of adapted affine opens on a resolved stratum

The component through a generic point has the reduced structure on
its closure. We retain those global labels in every chart and on
distinguished refinements, so a fixed set of labels refers to one
scheme-theoretic intersection across all charts.
-/

namespace BinomialPowerSums.BoundaryResolution
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
  DivisorialLog
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme} {f : X ⟶ Spec (.of k)}

/-- The complement of the reduced boundary is precisely the locus avoiding
all specializations of its component labels. -/
theorem mem_boundary_compl_iff (E : X.IdealSheafData) (y : X) :
    y ∈ E.support.compl ↔ ∀ i : E.support.genericPoints, ¬ (i : X) ⤳ y := by
  change y ∉ E.support ↔ _
  constructor
  · exact fun h i hs => h (hs.mem_closed E.support.isClosed i.property.1)
  · intro h hy
    obtain ⟨η, hη, hs⟩ := E.support.exists_mem_genericPoints_specializes hy
    exact h ⟨η, hη⟩ hs

/-- Convert an SNC chart to an adapted chart with labeled component equations. -/
def SncChartAt.labeled {ι : Type} {η : ι → X} {x : X}
    (C : SncChartAt f (reducedComponent η) x)
    (U : X.Opens) (hU : ∀ y : X, y ∈ U ↔ ∀ i, ¬ η i ⤳ y) :
    ComponentChart f U (C.ambient.1.ι ''ᵁ C.U.1) (reducedComponent η) :=
  componentChartOfCoordinates f U η hU C.ambient.1 C.U C.center C.center_mem C.coords
    ((etale_toAffineSpace_iff (C.ambient.1.ι ≫ f) C.U.2 C.coords).mp C.etale)
    C.normal C.equations C.absent

namespace ResolvedOpen
variable [CharZero k] {U : Scheme} {j : U ⟶ X} [IsOpenImmersion j] (R : ResolvedOpen j f)

/-- Global labels for the reduced components. -/
abbrev components := reducedComponent (fun i : R.boundary.support.genericPoints => (i : R.sequence.last))

/-- Every point has a chart recording the actual component ideals. -/
theorem component_cover (x : R.sequence.last) :
    ∃ V : R.sequence.last.Opens, x ∈ V ∧
      Nonempty (ComponentChart R.toBase R.boundary.support.compl V R.components) := by
  obtain ⟨C⟩ := R.exactChart x
  exact ⟨C.ambient.1.ι ''ᵁ C.U.1, ⟨⟨x, C.mem_ambient⟩, C.mem, rfl⟩,
    ⟨SncChartAt.labeled (η := fun i : R.boundary.support.genericPoints => (i : R.sequence.last))
      C _ (mem_boundary_compl_iff R.boundary)⟩⟩

/-- The component charts form a basis, with the same global labels. -/
theorem componentBasis :
    TopologicalSpace.Opens.IsBasis (Set.range (fun V : {V : R.sequence.last.Opens //
      Nonempty (ComponentChart R.toBase R.boundary.support.compl V R.components)} => V.val)) :=
  componentChart_isBasis _ _ _ R.component_cover

/-- Every point of the resolved scheme has an adapted affine neighborhood. -/
theorem adapted_cover (x : R.sequence.last) :
    ∃ V : R.sequence.last.Opens, x ∈ V ∧ Nonempty (Adapted R.toBase R.boundary.support.compl V) := by
  obtain ⟨V, hx, ⟨C⟩⟩ := R.component_cover x
  exact ⟨V, hx, ⟨C.toAdapted⟩⟩

/-- The adapted affine opens form a topological basis of the resolution. -/
theorem chartBasis :
    TopologicalSpace.Opens.IsBasis (Set.range (fun V : {V : R.sequence.last.Opens //
      Nonempty (Adapted R.toBase R.boundary.support.compl V)} => V.val)) :=
  adapted_isBasis _ _ R.adapted_cover

/-- All intersections are smooth and proper over the parameter field.
The empty index set recovers the entire compactification. -/
theorem smooth_proper_stratum (T : Finset R.boundary.support.genericPoints) :
    let J := stratumIdeal R.components T
    Smooth (J.subschemeι ≫ R.toBase) ∧ IsProper (J.subschemeι ≫ R.toBase) := by
  by_cases hT : T.Nonempty
  · let n := T.card - 1
    have hcard : Fintype.card T = n + 1 := by
      rw [Fintype.card_coe]
      exact (Nat.sub_add_cancel (Finset.card_pos.mpr hT)).symm
    let e := Fintype.equivFinOfCardEq hcard
    let i := fun a : Fin (n+1) => (e.symm a).val
    have h : stratumIdeal R.components T = componentIntersection R.boundary i := by
      exact (e.symm.iSup_comp (g := fun a : T => R.components a.val)).symm
    dsimp only
    rw [h]
    exact R.strata n i
  · have hbot : stratumIdeal R.components T = ⊥ :=
      bot_unique (iSup_le fun i : T => (hT ⟨i.1, i.2⟩).elim)
    have : IsIso (stratumIdeal R.components T).subschemeι :=
      (isIso_subschemeι_iff_eq_bot _).mpr hbot
    have := R.smooth
    have := R.proper
    exact ⟨inferInstance, inferInstance⟩

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
