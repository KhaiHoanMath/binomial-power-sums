import BinomialPowerSums.DivisorialIntersections
import BinomialPowerSums.CartierCrossingFaceForms
import Mathlib.Data.Finset.Preimage

/-! # From coordinate faces to global boundary intersections

Normal labels have two injective maps, one to coframe positions and
one to global components. Passing to sets of a given cardinality indexes
the same residues. All remaining global summands on the chart vanish.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
  CrossingResidue CartierCrossing ClosedForms
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false

/-- An unordered set of exactly `w` distinct labels. -/
abbrev Labels (J : Type*) (w : ℕ) := {T : Finset J // T.card = w}

namespace Labels
variable {J L : Type*} {w : ℕ} (e : J ↪ L)

/-- Transport a set of labels along an embedding. -/
def map (T : Labels J w) : Labels L w :=
  ⟨T.1.map e, (Finset.card_map e).trans T.2⟩

theorem map_injective : Function.Injective (map (w := w) e) := by
  intro T T' h
  exact Subtype.ext (Finset.map_injective e (congrArg Subtype.val h))

theorem mem_range_map (S : Labels L w) :
    S ∈ Set.range (map e) ↔ (S.1 : Set L) ⊆ Set.range e := by
  constructor
  · rintro ⟨T, rfl⟩
    exact Finset.coe_map_subset_range e T.1
  · intro h
    let T := S.1.preimage e e.injective.injOn
    have hT : T.map e = S.1 := by
      apply Finset.coe_injective
      rw [Finset.coe_map, Finset.coe_preimage, Set.image_preimage_eq_of_subset h]
    exact ⟨⟨T, (Finset.card_map e).symm.trans ((congrArg Finset.card hT).trans S.2)⟩,
      Subtype.ext hT⟩

/-- Only faces carried by the embedding are retained. -/
def carried (w : ℕ) :
    Labels J w ≃ {S : Labels L w // (S.1 : Set L) ⊆ Set.range e} :=
  Equiv.ofBijective (fun T => ⟨map e T, Finset.coe_map_subset_range e T.1⟩) <| by
    refine ⟨fun _ _ h => map_injective e (congrArg Subtype.val h), ?_⟩
    rintro ⟨S, hS⟩
    obtain ⟨T, rfl⟩ := (mem_range_map e S).mpr hS
    exact ⟨T, rfl⟩

end Labels

open scoped Classical in
private theorem mem_components {J : Type u} {d : ℕ} (a : J ↪ Fin d) (j : Fin d) :
    j ∈ components a ↔ j ∈ Set.range a := by
  simp only [components, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]

namespace ComponentChart
variable {p : X ⟶ Spec (.of K)} {U V : Opens X} {D : ι → X.IdealSheafData}
  (C : ComponentChart p U V D) {w : ℕ}

/-- Map from local normal labels to positions in the ambient coframe. -/
def activeFace (T : Labels C.I w) : ActiveFace (components C.normal) w :=
  ⟨Labels.map C.normal T, by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact (mem_components C.normal _).mpr ⟨i, rfl⟩⟩

/-- The affine calculation uses precisely these sets of coframe positions. -/
def activeEquiv (w : ℕ) : Labels C.I w ≃ ActiveFace (components C.normal) w :=
  Equiv.ofBijective C.activeFace <| by
    refine ⟨fun _ _ h => Labels.map_injective C.normal (congrArg Subtype.val h), ?_⟩
    rintro ⟨S, hS⟩
    have hs : (S.1 : Set (Fin C.dim)) ⊆ Set.range C.normal :=
      fun _ hj => (mem_components C.normal _).mp (hS hj)
    obtain ⟨T, rfl⟩ := (Labels.mem_range_map C.normal S).mpr hs
    exact ⟨T, rfl⟩

/-- Labels of the global components recorded on this chart. -/
abbrev visible (w : ℕ) :=
  {S : Labels ι w // (S.1 : Set ι) ⊆ Set.range C.component}

/-- Global indexing of the affine residues, without any choice of order. -/
def visibleEquiv (w : ℕ) : Labels C.I w ≃ C.visible w := Labels.carried C.component w

/-- The global intersection on a label outside the image contributes zero. -/
theorem stratum_subsingleton (S : Labels ι w)
    (hS : ¬ (S.1 : Set ι) ⊆ Set.range C.component) :
    Subsingleton (stratum p (stratumIdeal D S.1) V) := by
  obtain ⟨j, hj, ha⟩ := Set.not_subset.mp hS
  exact C.absent_stratum S.1 hj ha

/-- The actual ideal in the affine residue formula agrees with the
ideal of the intersection of the global components. -/
theorem active_ideal (T : Labels C.I w) :
    (stratumIdeal D (C.visibleEquiv w T).1.1).ideal ⟨V, C.affine⟩ =
      faceIdeal (chartFactor C.normal C.equation) (C.activeFace T).1.1 := by
  refine (C.intersection_ideal T.1).trans ?_
  unfold faceIdeal
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨C.normal i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, chartFactor_normal _ _ i⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, hi, (chartFactor_normal _ _ i).symm⟩

/-- The ring in the local residue computation is the algebra of
functions on the corresponding open of the global intersection. -/
def activeAlgebra (T : Labels C.I w) :
    FaceRing (chartFactor C.normal C.equation) (C.activeFace T).1.1 ≃ₐ[K]
      stratum p (stratumIdeal D (C.visibleEquiv w T).1.1) V :=
  ClosedForms.quotientEquiv p _ ⟨V, C.affine⟩ (C.active_ideal T)

@[simp] theorem activeAlgebra_mk (T : Labels C.I w) (a : ambient p V) :
    C.activeAlgebra T (Ideal.Quotient.mk _ a) =
      toStratum p (stratumIdeal D (C.visibleEquiv w T).1.1) V a :=
  ClosedForms.quotientEquiv_mk p _ ⟨V, C.affine⟩ (C.active_ideal T) a

end ComponentChart
end
end BinomialPowerSums.DivisorialLog
