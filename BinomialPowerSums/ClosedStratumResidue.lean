import BinomialPowerSums.DivisorialAffineResidue
import BinomialPowerSums.DivisorialStrataSections

/-! # Residue with values in the closed stratum complexes

On a component chart the residue of the weight w+1 quotient takes values
in the sections of the family of all intersections of size w+1, with the
order fixed globally. The cochain differential acquires sign (-1)^(w+1).
-/

namespace BinomialPowerSums.DivisorialLog.ComponentChart
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open LogBoundary CrossingResidue UniversalExterior CartierCrossing ClosedForms
open scoped Classical
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
variable {p : X ⟶ Spec (.of K)} {U V : X.Opens} {D : ι → X.IdealSheafData}
variable (C : ComponentChart p U V D)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

private theorem unit_single {w q : ℕ} (hV : IsAffineOpen V) (T : Labels ι w)
    (x : stratumForms p D V q T) :
    strataFormsEquiv p D w hV q
      (Pi.single (M := fun S : Labels ι w => stratumForms p D V q S) T x) =
      Pi.single (M := fun S : Labels ι w => sections p (stratumIdeal D S.1) V q) T
        (ClosedForms.unit p (stratumIdeal D T.1) V q x) := by
  funext S
  rw [strataFormsEquiv_apply]
  by_cases h : S = T
  · subst S
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- A term on a single active face remains supported on the corresponding
global intersection. Its value is the oriented pullback to that stratum. -/
theorem faceSectionsEquiv_single {w q : ℕ} (T : Labels C.I w)
    (x : C.coordinateForms q (C.activeFace T)) :
    C.faceSectionsEquiv w q (Pi.single (M := C.coordinateForms q) (C.activeFace T) x) =
      Pi.single (M := fun S : Labels ι w => sections p (stratumIdeal D S.1) V q)
        (Labels.map C.component T)
        (ClosedForms.unit p (C.intersection T.1) V q
          (C.orientation T • pullForm (C.activeAlgebra T).toAlgHom q x)) := by
  exact (congrArg (strataFormsEquiv p D w C.affine q) (C.faceEquiv_single T x)).trans
    (unit_single C.affine (Labels.map C.component T) _)

/-- The intrinsic graded quotient in degree w+1+q identifies with the
sections of ordinary q-forms on the intersections. -/
def strataResidue (w q : ℕ) :
    gradeTerm p U w (w+1+q) (op V) ≃ₗ[K] strataSections p D (w+1) V q :=
  (C.toAdapted.affineResidue w q).trans (C.faceSectionsEquiv (w+1) q)

/-- Signed compatibility with the differentials. -/
theorem strataResidue_d (w q : ℕ) (x : gradeTerm p U w (w+1+q) (op V)) :
    C.strataResidue w (q+1) ((gradeDifferential p U w (w+1+q)).app (op V) x) =
      (-1:ℤ)^(w+1) • strataD p D (w+1) V q (C.strataResidue w q x) := by
  rw [strataResidue, LinearEquiv.trans_apply, C.toAdapted.affineResidue_d, map_zsmul,
    C.faceSectionsEquiv_d]
  rfl

end
end BinomialPowerSums.DivisorialLog.ComponentChart
