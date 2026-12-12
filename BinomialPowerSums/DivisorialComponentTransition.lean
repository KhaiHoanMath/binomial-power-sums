import BinomialPowerSums.DivisorialIntersections
import BinomialPowerSums.DivisorialResidueCoordinates

/-! # Restriction of component equations between arbitrary adapted charts

Extend the local list of equations by the unit equation for missing
components. On restriction each equation changes by a unit because it
is a regular generator of the same ideal. Its logarithmic derivative
therefore changes by a regular differential.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite SchemeForms
  ClosedForms KaehlerDifferential LogBoundary
open scoped Classical
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false

abbrev puncture (p : X ⟶ Spec (.of K)) (U V : Opens X) :=
  (regularAlgebras p).obj (puncturedOpen U (op V))

abbrev punctureMap (p : X ⟶ Spec (.of K)) (U : Opens X) {V W : Opens X} (a : W ⟶ V) :=
  ((regularAlgebras p).map ((Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op.map a.op)).hom

theorem punctureMap_naturality (p : X ⟶ Spec (.of K)) (U : Opens X)
    {V W : Opens X} (a : W ⟶ V) :
    (toPuncturedRing p U (op W)).comp (ambientMap p a) =
      (punctureMap p U a).comp (toPuncturedRing p U (op V)) := by
  let F := regularAlgebras p
  let i (Z : Opens X) : op Z ⟶ puncturedOpen U (op Z) :=
    (homOfLE ((Opens.functor_map_eq_inf U Z).le.trans inf_le_left)).op
  change (F.map a.op ≫ F.map (i W)).hom =
    (F.map (i V) ≫ F.map ((Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op.map a.op)).hom
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem unit_of_equal_regular_ideals {A : Type u} [CommRing A] {a b : A}
    (h : Ideal.span {a} = Ideal.span {b}) (hr : IsLeftRegular b) :
    ∃ u : Aˣ, a = (u : A) * b := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
    (show a ∈ Ideal.span {b} by rw [← h]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp
    (show b ∈ Ideal.span {a} by rw [h]; exact Ideal.subset_span (Set.mem_singleton _))
  have hcd : c * d = 1 := hr (by
    change b * (c * d) = b * 1
    rw [← mul_assoc, ← hc, ← hd, mul_one])
  exact ⟨⟨c, d, hcd, (mul_comm _ _).trans hcd⟩, hc.trans (mul_comm _ _)⟩

namespace ComponentChart
variable {p : X ⟶ Spec (.of K)} {U V W : Opens X} {D : ι → X.IdealSheafData}
  (C : ComponentChart p U V D) (C' : ComponentChart p U W D)

/-- The equation of a global component, extended to one if omitted. -/
def equationAt (j : ι) : ambient p V :=
  if h : j ∈ Set.range C.component then C.equation h.choose else 1

@[simp] theorem equationAt_component (i : C.I) :
    C.equationAt (C.component i) = C.equation i := by
  unfold equationAt
  split_ifs with h
  · rw [C.component.injective h.choose_spec]
  · exact (h ⟨i, rfl⟩).elim

theorem equationAt_absent {j : ι} (h : j ∉ Set.range C.component) :
    C.equationAt j = 1 := dif_neg h

theorem equationAt_ideal (j : ι) :
    (D j).ideal ⟨V, C.affine⟩ = Ideal.span {C.equationAt j} := by
  by_cases h : j ∈ Set.range C.component
  · obtain ⟨i, rfl⟩ := h
    rw [C.equationAt_component]
    exact C.equations i
  · rw [C.absent j h, C.equationAt_absent h]
    exact Ideal.span_singleton_one.symm

theorem equationAt_regular (j : ι) : IsLeftRegular (C.equationAt j) := by
  by_cases h : j ∈ Set.range C.component
  · obtain ⟨i, rfl⟩ := h
    rw [C.equationAt_component]
    exact C.regular i
  · rw [C.equationAt_absent h]
    exact fun x y h => by simpa using h

/-- The two restricted local equations of one component are associated. -/
theorem equationAt_restrict (a : W ⟶ V) (j : ι) :
    ∃ u : (ambient p W)ˣ, ambientMap p a (C.equationAt j) = (u : ambient p W) * C'.equationAt j := by
  apply unit_of_equal_regular_ideals _ (C'.equationAt_regular j)
  have h := (D j).map_ideal' (U := ⟨W, C'.affine⟩) (V := ⟨V, C.affine⟩) a.op
  rw [C.equationAt_ideal, C'.equationAt_ideal, Ideal.map_span, Set.image_singleton] at h
  exact h

/-- The equation as a unit on the intersection with the open complement. -/
def unitAt (j : ι) : (puncture p U V)ˣ :=
  if h : j ∈ Set.range C.component then C.boundaryUnit h.choose else 1

@[simp] theorem unitAt_component (i : C.I) :
    C.unitAt (C.component i) = C.boundaryUnit i := by
  unfold unitAt
  split_ifs with h
  · rw [C.component.injective h.choose_spec]
  · exact (h ⟨i, rfl⟩).elim

theorem unitAt_absent {j : ι} (h : j ∉ Set.range C.component) :
    C.unitAt j = 1 := dif_neg h

theorem equationAt_unit (j : ι) :
    toPuncturedRing p U (op V) (C.equationAt j) = (C.unitAt j : puncture p U V) := by
  by_cases h : j ∈ Set.range C.component
  · obtain ⟨i, rfl⟩ := h
    rw [C.equationAt_component, C.unitAt_component]
    exact C.boundaryUnit_eq i
  · rw [C.equationAt_absent h, C.unitAt_absent h, map_one, Units.val_one]

private instance punctureAlgebra (p : X ⟶ Spec (.of K)) (U V : Opens X) :
    Algebra (ambient p V) (puncture p U V) := (toPuncturedRing p U (op V)).toRingHom.toAlgebra

/-- The restricted unit differs by the image of a unit on the whole smaller chart. -/
theorem unitAt_restrict (a : W ⟶ V) (j : ι) :
    ∃ u : (ambient p W)ˣ, Units.map (punctureMap p U a).toRingHom.toMonoidHom (C.unitAt j) =
      Units.map (algebraMap (ambient p W) (puncture p U W)).toMonoidHom u * C'.unitAt j := by
  obtain ⟨u, hu⟩ := C.equationAt_restrict C' a j
  refine ⟨u, Units.ext ?_⟩
  let ρ := toPuncturedRing p U (op W)
  change punctureMap p U a (C.unitAt j : puncture p U V) =
    ρ (u : ambient p W) * (C'.unitAt j : puncture p U W)
  have h := AlgHom.congr_fun (punctureMap_naturality p U a) (C.equationAt j)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hu, map_mul, C.equationAt_unit, C'.equationAt_unit] at h
  exact h.symm

/-- The logarithmic differential of a fixed global component is well-defined
modulo regular forms across arbitrary affine chart restrictions. -/
theorem dlog_restrict (a : W ⟶ V) (j : ι) :
    pullOne (punctureMap p U a) (dlog (K := K) (C.unitAt j)) - dlog (C'.unitAt j) ∈
      regularOne (A := ambient p W) (K := K) := by
  obtain ⟨u, hu⟩ := C.unitAt_restrict C' a j
  have hd : pullOne (punctureMap p U a) (dlog (K := K) (C.unitAt j)) =
      dlog (Units.map (punctureMap p U a).toRingHom.toMonoidHom (C.unitAt j)) := by
    rw [dlog, pullOne_smul, pullOne_D, dlog, ← map_inv]
    rfl
  rw [hd, hu]
  exact dlog_unit_change u (C'.unitAt j)

end ComponentChart
end
end BinomialPowerSums.DivisorialLog
