import BinomialPowerSums.DivisorialParameterSymbol
import BinomialPowerSums.DivisorialStrataParameter
import BinomialPowerSums.DivisorialResidueGluing

/-! # Compatibility of Poincaré residue with the Katz–Oda sequence

On the graded quotient, the square for projection commutes. The square
for insertion of dz has precisely the sign (-1)^k of moving dz behind
the k logarithmic differentials. Both identities use actual sheaf
sections on the scheme-theoretic intersections. -/

namespace BinomialPowerSums.DivisorialLog.ComponentChart
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms
open ParameterCotangent UniversalExterior
open scoped ExteriorAlgebra Classical
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι] {p : X ⟶ Spec (.of K)}
  {D : ι → X.IdealSheafData} {U V : X.Opens}
variable (C : ComponentChart p U V D) (E : ComponentChart (absoluteStructure p ℚ) U V D)
  (hu : ∀ j, E.unitAt j = C.unitAt j)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

include hu
private theorem project_symbol {w q : ℕ} (T : Labels ι (w+1))
    (η : ⋀[ambient (absoluteStructure p ℚ) V]^q Ω[ambient (absoluteStructure p ℚ) V⁄ℚ]) :
    C.strataResidue w q (gradeProject p U V C.toAdapted.affine_cut w (w+1+q) (E.symbol T η)) =
      strataProject p D (w+1) V q (E.strataResidue w q (E.symbol T η)) := by
  rw [C.gradeProject_symbol E hu, C.strataResidue_symbol, E.strataResidue_symbol]
  funext S
  rw [strataProject_apply]
  by_cases h : S = T
  · subst S
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact (sectionProject_fromAmbient p (stratumIdeal D T.1) V q η).symm
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

private theorem insert_symbol {w q : ℕ} (T : Labels ι (w+1))
    (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    E.strataResidue w (q+1) (gradeInsert p U V C.toAdapted.affine_cut w (w+1+q) (C.symbol T η)) =
      (-1:ℤ)^(w+1) • strataInsert p D (w+1) V q (C.strataResidue w q (C.symbol T η)) := by
  rw [C.gradeInsert_symbol E hu, map_zsmul, E.strataResidue_symbol, C.strataResidue_symbol]
  apply congrArg ((-1:ℤ)^(w+1) • ·)
  funext S
  rw [strataInsert_apply]
  by_cases h : S = T
  · subst S
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact (sectionInsert_fromAmbient p (stratumIdeal D T.1) V q η).symm
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

/-- The right square on the graded quotient. -/
theorem strataResidue_project (w q : ℕ) (x : gradeTerm (absoluteStructure p ℚ) U w (w+1+q) (op V)) :
    C.strataResidue w q (gradeProject p U V C.toAdapted.affine_cut w (w+1+q) x) =
      strataProject p D (w+1) V q (E.strataResidue w q x) := by
  obtain ⟨η,rfl⟩ := E.sum_symbols x
  simp only [map_sum]
  exact Finset.sum_congr rfl fun T _ => C.project_symbol E hu _ (η T)

/-- The left square on the graded quotient, with the residue shift sign. -/
theorem strataResidue_insert (w q : ℕ) (x : gradeTerm p U w (w+1+q) (op V)) :
    E.strataResidue w (q+1) (gradeInsert p U V C.toAdapted.affine_cut w (w+1+q) x) =
      (-1:ℤ)^(w+1) • strataInsert p D (w+1) V q (C.strataResidue w q x) := by
  obtain ⟨η,rfl⟩ := C.sum_symbols x
  simp only [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ => C.insert_symbol E hu _ (η T)

end
end BinomialPowerSums.DivisorialLog.ComponentChart
