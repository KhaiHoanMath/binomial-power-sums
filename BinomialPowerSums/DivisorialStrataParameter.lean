import BinomialPowerSums.ClosedStratumParameter
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Parameter operations on a family of closed intersections

The two arrows of the Katz–Oda sequence act on the individual direct
images. This description of their product does not require the global
set of components to be finite. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior ClosedForms
open ParameterCotangent
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} {ι : Type} (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData)
    (w : ℕ) (V : X.Opens) (q : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
local notation "p₀" => absoluteStructure p ℚ

abbrev relativeStrata :=
  (ModuleCat.restrictScalars.{0} (algebraMap ℚ K)).obj (strataSections p D w V q)

/-- Projection on all intersections, with relative forms viewed over ℚ. -/
def strataProject : strataSections p₀ D w V q ⟶ relativeStrata p D w V q :=
  ModuleCat.ofHom (X:=strataSections p₀ D w V q) (Y:=relativeStrata p D w V q)
    (AddMonoidHom.toRatLinearMap (M₂:=relativeStrata p D w V q)
    { toFun := fun x T => sectionProject p (stratumIdeal D T.1) V q (x T)
      map_zero' := funext fun T => (sectionProject p (stratumIdeal D T.1) V q).hom.map_zero
      map_add' := fun x y => funext fun T =>
        (sectionProject p (stratumIdeal D T.1) V q).hom.map_add (x T) (y T) })

/-- Insertion of dz on all intersections, before the residue shift. -/
def strataInsert : relativeStrata p D w V q ⟶ strataSections p₀ D w V (q+1) :=
  ModuleCat.ofHom (X:=relativeStrata p D w V q) (Y:=strataSections p₀ D w V (q+1))
    (AddMonoidHom.toRatLinearMap (M:=relativeStrata p D w V q)
    { toFun := fun x T => sectionInsert p (stratumIdeal D T.1) V q (x T)
      map_zero' := funext fun T => (sectionInsert p (stratumIdeal D T.1) V q).hom.map_zero
      map_add' := fun x y => funext fun T =>
        (sectionInsert p (stratumIdeal D T.1) V q).hom.map_add (x T) (y T) })

theorem strataProject_apply (x : strataSections p₀ D w V q) (T : Labels ι w) :
    strataProject p D w V q x T = sectionProject p (stratumIdeal D T.1) V q (x T) := rfl

theorem strataInsert_apply (x : strataSections p D w V q) (T : Labels ι w) :
    strataInsert p D w V q x T = sectionInsert p (stratumIdeal D T.1) V q (x T) := rfl

end
end BinomialPowerSums.DivisorialLog
