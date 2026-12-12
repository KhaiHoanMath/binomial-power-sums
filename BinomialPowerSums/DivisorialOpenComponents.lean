import BinomialPowerSums.DivisorialOpenChart
import BinomialPowerSums.DivisorialComponents
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Global component labels for an open chart
The ideal of a boundary component on a nested open agrees with the
ideal of the component on the corresponding open in the ambient scheme.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Scheme.IdealSheafData
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false

theorem open_component_ideal (J : X.IdealSheafData) (W : X.Opens)
    (V : (W : Scheme).affineOpens) :
    (J.comap W.ι).ideal V = J.ideal ⟨W.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W.ι⟩ := by
  rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
  rfl

/-- An absent component has the unit ideal on the affine chart. -/
theorem ideal_top_of_absent (J : X.IdealSheafData) (V : X.affineOpens)
    (h : J.comap V.1.ι = ⊤) : J.ideal V = ⊤ := by
  have : IsAffine (V.1 : Scheme) := V.2
  have e := open_component_ideal J V.1 ⟨⊤, isAffineOpen_top _⟩
  rw [h, ideal_top, Pi.top_apply] at e
  have eq : V = (⟨V.1.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion V.1.ι⟩ :
      X.affineOpens) := Subtype.ext (by simp)
  exact eq.symm ▸ e.symm

/-- Lifting the adapted chart to the ambient scheme preserves all
component equations, including the unit ideals for missing components. -/
def ComponentChart.ofOpen {p : X ⟶ Spec (.of K)} {W : X.Opens} {V : (W : Scheme).Opens}
    {U : X.Opens} {D : ι → X.IdealSheafData}
    (C : ComponentChart (W.ι ≫ p) (W.ι ⁻¹ᵁ U) V (fun i => (D i).comap W.ι)) :
    ComponentChart p U (W.ι ''ᵁ V) D where
  toAdapted := C.toAdapted.ofOpen
  component := C.component
  equations i := (open_component_ideal _ W ⟨V, C.affine⟩).symm.trans (C.equations i)
  absent j hj := (open_component_ideal _ W ⟨V, C.affine⟩).symm.trans (C.absent j hj)

end
end BinomialPowerSums.DivisorialLog
