import BinomialPowerSums.ClosedStratumFamily
import BinomialPowerSums.DivisorialFaceLabels

/-! # The closed strata of one depth

The target of residue of weight w, before the degree shift, is the
product of the de Rham complexes of all w-fold intersections, each
pushed forward to the ambient scheme. Its sections on an affine chart
are determined by the labels visible on that chart.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open ClosedForms
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
variable (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData) (w : ℕ)
set_option backward.isDefEq.respectTransparency false

/-- One factor for every set of w distinct global component labels. -/
abbrev strataComplex := familyComplex p (fun T : Labels ι w => stratumIdeal D T.1)

abbrev strataSections (V : X.Opens) (q : ℕ) := ((strataComplex p D w).X q).obj.obj (op V)

abbrev strataD (V : X.Opens) (q : ℕ) := ((strataComplex p D w).d q (q+1)).hom.app (op V)

abbrev strataRestrict {V W : X.Opens} (a : W ⟶ V) (q : ℕ) :=
  ((strataComplex p D w).X q).obj.map a.op

theorem strataD_apply (V : X.Opens) (q : ℕ) (x : strataSections p D w V q) (T : Labels ι w) :
    strataD p D w V q x T = sectionsD p (stratumIdeal D T.1) V q (x T) :=
  familyD_apply p (fun T : Labels ι w => stratumIdeal D T.1) V q x T

theorem strataRestrict_apply {V W : X.Opens} (a : W ⟶ V) (q : ℕ)
    (x : strataSections p D w V q) (T : Labels ι w) :
    strataRestrict p D w a q x T = ClosedForms.restrict p (stratumIdeal D T.1) a q (x T) := rfl

namespace ComponentChart
variable {p D w} {U V : X.Opens} (C : ComponentChart p U V D)

/-- A missing label gives zero sections in every exterior degree. -/
theorem missing_sections (T : Labels ι w) (hT : ¬ (T.1 : Set ι) ⊆ Set.range C.component) (q : ℕ) :
    Subsingleton (sections p (stratumIdeal D T.1) V q) :=
  sections_subsingleton p _ ⟨V, C.affine⟩ (C.stratum_subsingleton T hT) q

/-- To compare sections of the product, it suffices to compare the
indices that occur in the chosen chart, even when there are none. -/
theorem strataSections_ext {q : ℕ} {x y : strataSections p D w V q}
    (h : ∀ T : Labels C.I w, x (C.visibleEquiv w T).1 = y (C.visibleEquiv w T).1) :
    x = y := by
  funext S
  by_cases hs : (S.1 : Set ι) ⊆ Set.range C.component
  · obtain ⟨T, hT⟩ := (C.visibleEquiv w).surjective ⟨S, hs⟩
    have ht := h T
    rw [hT] at ht
    exact ht
  · exact (C.missing_sections S hs q).elim _ _

end ComponentChart
end
end BinomialPowerSums.DivisorialLog
