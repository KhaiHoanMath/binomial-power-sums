import BinomialPowerSums.DivisorialFaceLabels

/-! # Comparing the chart and global residue orientations

The global order of the boundary labels can differ from the order of
their equations in an étale coframe. The permutation between them acts
on a wedge with any number of trailing tangent factors by its sign.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Equiv
open scoped ExteriorAlgebra
universe u
variable {w q : ℕ}

namespace Labels

/-- Enumerate a set of labels in the order given by an embedding. -/
def enumerate {J L : Type*} [LinearOrder L] (e : J ↪ L) (T : Labels J w) :
    Fin w ≃ ↥T.1 :=
  ((T.1.map e).orderIsoOfFin ((Finset.card_map e).trans T.2)).toEquiv.trans
    (Finset.equivMap e T.1).symm

theorem enumerate_apply {J L : Type*} [LinearOrder L] (e : J ↪ L) (T : Labels J w) (i : Fin w) :
    e (enumerate e T i).1 = (T.1.map e).orderEmbOfFin ((Finset.card_map e).trans T.2) i := by
  rw [← Finset.equivMap_apply_coe, enumerate, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Reorder only the first block of factors of a decomposable wedge. -/
theorem wedge_append_perm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (σ : Perm (Fin w)) (x : Fin w → M) (y : Fin q → M) :
    exteriorPower.ιMulti R (w+q) (Fin.append (x ∘ σ) y) =
      Perm.sign σ • exteriorPower.ιMulti R (w+q) (Fin.append x y) := by
  let π := finSumFinEquiv.permCongr (Perm.sumCongr σ (1 : Perm (Fin q)))
  have hπ : Perm.sign π = Perm.sign σ := by
    rw [show π = _ from rfl, Perm.sign_permCongr, Perm.sign_sumCongr, map_one, mul_one]
  have h : Fin.append (x ∘ σ) y = Fin.append x y ∘ π := by
    funext i
    refine Fin.addCases (m := w) (n := q) (fun j => ?_) (fun j => ?_) i
    · simp [π, Equiv.permCongr_apply]
    · simp [π, Equiv.permCongr_apply]
  rw [h, AlternatingMap.map_perm, hπ]

end Labels

namespace ComponentChart
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
  {p : X ⟶ Spec (.of K)} {U V : Opens X} {D : ι → X.IdealSheafData}
  (C : ComponentChart p U V D) (T : Labels C.I w)

/-- The order used by the affine residue calculation. -/
abbrev chartOrder := Labels.enumerate C.normal T

@[simp] theorem normal_chartOrder (i : Fin w) :
    C.normal (C.chartOrder T i).1 =
      (C.activeFace T).1.1.orderEmbOfFin (C.activeFace T).1.2 i :=
  Labels.enumerate_apply C.normal T i

variable [LinearOrder ι]

/-- The order used for the global component labels. -/
abbrev globalOrder := Labels.enumerate C.component T

@[simp] theorem component_globalOrder (i : Fin w) :
    C.component (C.globalOrder T i).1 =
      (C.visibleEquiv w T).1.1.orderEmbOfFin (C.visibleEquiv w T).1.2 i :=
  Labels.enumerate_apply C.component T i

/-- The permutation carrying global indices to the corresponding chart indices. -/
def reorder : Perm (Fin w) := (C.globalOrder T).trans (C.chartOrder T).symm

@[simp] theorem chartOrder_reorder (i : Fin w) :
    C.chartOrder T (C.reorder T i) = C.globalOrder T i :=
  (C.chartOrder T).apply_symm_apply _

/-- Change of orientation for the residue on this set of components. -/
def orientation : ℤˣ := Perm.sign (C.reorder T)

/-- Changing the order of the logarithmic slots preserves every tangent
factor and contributes exactly the orientation of the label permutation. -/
theorem orientation_wedge {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : C.I → M) (y : Fin q → M) :
    exteriorPower.ιMulti R (w+q) (Fin.append (fun i => x (C.globalOrder T i).1) y) =
      C.orientation T • exteriorPower.ιMulti R (w+q)
        (Fin.append (fun i => x (C.chartOrder T i).1) y) := by
  simpa only [orientation, Function.comp_def, chartOrder_reorder] using
    Labels.wedge_append_perm (R := R) (C.reorder T) (fun i => x (C.chartOrder T i).1) y

end ComponentChart
end
end BinomialPowerSums.DivisorialLog
