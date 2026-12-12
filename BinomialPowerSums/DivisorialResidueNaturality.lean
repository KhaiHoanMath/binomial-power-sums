import BinomialPowerSums.DivisorialStrataNormalization

/-! # Naturality of the residue isomorphism on component charts

All graded classes are finite sums of symbols with ordinary ambient
coefficients. Restriction of a symbol to a smaller chart preserves its
global labels, even when the associated stratum becomes empty. This also
proves independence from the chart on a fixed open. -/

namespace BinomialPowerSums.DivisorialLog.ComponentChart
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms UniversalExterior
open scoped Classical ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
    {p : X ⟶ Spec (.of K)} {U V W : Opens X} {D : ι → X.IdealSheafData}
    (C : ComponentChart p U V D) (C' : ComponentChart p U W D) {w q : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

/-- No finiteness hypothesis on the global family is needed: the sum
runs only over those labels present on the given chart. -/
theorem sum_symbols (x : gradeTerm p U w (w+1+q) (op V)) :
    ∃ η : Labels C.I (w+1) → ⋀[ambient p V]^q Ω[ambient p V⁄K],
      (∑ T, C.symbol (Labels.map C.component T) (η T)) = x := by
  choose η hη using fun T : Labels C.I (w+1) =>
    fromAmbient_surjective p (C.intersection T.1) C.affine q
      (C.strataResidue w q x (Labels.map C.component T))
  refine ⟨η,(C.strataResidue w q).injective ?_⟩
  rw [map_sum]
  apply C.strataSections_ext
  intro T
  change (∑ L, C.strataResidue w q (C.symbol (Labels.map C.component L) (η L)))
    (Labels.map C.component T) = _
  rw [Finset.sum_apply, Finset.sum_eq_single T]
  · rw [C.strataResidue_symbol,Pi.single_eq_same]
    exact hη T
  · intro L _ hL
    rw [C.strataResidue_symbol, Pi.single_eq_of_ne (fun h =>
      hL (Labels.map_injective C.component h.symm))]
  · intro h
    exact (h (Finset.mem_univ T)).elim

private theorem restrict_symbol (a : W ⟶ V) (T : Labels ι (w+1))
    (η : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    C'.strataResidue w q ((gradePresheaf p U w (w+1+q)).map a.op (C.symbol T η)) =
      strataRestrict p D (w+1) a q (C.strataResidue w q (C.symbol T η)) := by
  rw [C.normalClass_restrict C' a, C'.strataResidue_symbol, C.strataResidue_symbol]
  funext S
  rw [strataRestrict_apply]
  by_cases h : S = T
  · subst S
    rw [Pi.single_eq_same, Pi.single_eq_same, fromAmbient_restrict]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- Restriction between any two component charts commutes with residue. -/
theorem strataResidue_restrict (a : W ⟶ V) (w q : ℕ) (x : gradeTerm p U w (w+1+q) (op V)) :
    C'.strataResidue w q ((gradePresheaf p U w (w+1+q)).map a.op x) =
      strataRestrict p D (w+1) a q (C.strataResidue w q x) := by
  obtain ⟨η,rfl⟩ := C.sum_symbols x
  simp only [map_sum]
  exact Finset.sum_congr rfl fun T _ => C.restrict_symbol C' a _ (η T)

/-- Distinct adapted coframes and local equations on the same open
give the same residue in the fixed order of the global components. -/
theorem strataResidue_eq (E : ComponentChart p U V D) (w q : ℕ)
    (x : gradeTerm p U w (w+1+q) (op V)) :
    C.strataResidue w q x = E.strataResidue w q x := by
  have h := E.strataResidue_restrict C (𝟙 V) w q x
  unfold strataRestrict at h
  rw [op_id,(gradePresheaf p U w (w+1+q)).map_id,((strataComplex p D (w+1)).X q).obj.map_id] at h
  exact h

end
end BinomialPowerSums.DivisorialLog.ComponentChart
