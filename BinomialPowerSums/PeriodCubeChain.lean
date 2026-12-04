import BinomialPowerSums.DeformedPeriods

/-! # One common torus–cube chain in each deformation degree

Flattening the disjoint cube blocks of a harmonic monomial is a coordinate
permutation. This preserves the restricted Lebesgue measures and makes all
its rational integrals integrals over the same cube of the prescribed dimension.
-/

namespace BinomialPowerSums.HarmonicPeriods

open Finset MeasureTheory Set MvPolynomial TorusSymbol
open scoped Topology

noncomputable section

abbrev CubeCoordinates (e : (Bool × ℕ) →₀ ℕ) := (i : Block e) × Fin (i.1.val.2+1)
abbrev BlockPoint (e : (Bool × ℕ) →₀ ℕ) := (i : Block e) → Fin (i.1.val.2+1) → ℝ

/-- A numbering of every individual interval coordinate in a harmonic monomial. -/
def numberCoordinates {d : ℕ} {P : MvPolynomial (Bool × ℕ) ℚ}
    (hP : IsWeightedHomogeneous (fun v : Bool × ℕ => v.2+1) P d)
    {e : (Bool × ℕ) →₀ ℕ} (he : e ∈ P.support) : CubeCoordinates e ≃ Fin d :=
  Fintype.equivFinOfCardEq (by simpa only [CubeCoordinates,Fintype.card_sigma,Fintype.card_fin] using block_dimension hP he)

/-- Group the coordinates of the standard cube into harmonic blocks. -/
def blocksEquiv {d : ℕ} {e : (Bool × ℕ) →₀ ℕ} (I : CubeCoordinates e ≃ Fin d) :
    (Fin d → ℝ) ≃ᵐ BlockPoint e where
  toFun x i k := x (I ⟨i,k⟩)
  invFun v j := v (I.symm j).1 (I.symm j).2
  left_inv x := by funext j; simp
  right_inv v := by
    funext i k
    exact congrArg (fun a : CubeCoordinates e => v a.1 a.2) (I.symm_apply_apply ⟨i,k⟩)
  measurable_toFun := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => measurable_pi_apply (I ⟨i,k⟩)
  measurable_invFun := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (I.symm j).2).comp (measurable_pi_apply (I.symm j).1)

/-- Regrouping coordinates preserves product Lebesgue measure on the cubes. -/
theorem measurePreserving_blocksEquiv {d : ℕ} {e : (Bool × ℕ) →₀ ℕ} (I : CubeCoordinates e ≃ Fin d) :
    MeasurePreserving (blocksEquiv I) (volume.restrict (cube d)) (blockMeasure e) := by
  apply MeasurePreserving.symm (blocksEquiv I).symm
  refine ⟨(blocksEquiv I).symm.measurable, ?_⟩
  rw [cube,volume_pi,Measure.restrict_pi_pi]
  refine (Measure.pi_eq fun S _ => ?_).symm
  let W (i : Block e) : Set (Fin (i.1.val.2+1)→ℝ) := univ.pi (fun k => S (I ⟨i,k⟩))
  have hpre : (blocksEquiv I).symm ⁻¹' (univ.pi S) = univ.pi W := by
    ext v
    change (∀ j ∈ (univ : Set (Fin d)), v (I.symm j).1 (I.symm j).2 ∈ S j) ↔
      ∀ i ∈ (univ : Set (Block e)), ∀ k ∈ (univ : Set (Fin (i.1.val.2+1))), v i k ∈ S (I ⟨i,k⟩)
    simp only [mem_univ,true_implies]
    constructor
    · intro h i k
      have hval := congrArg (fun a : CubeCoordinates e => v a.1 a.2) (I.symm_apply_apply ⟨i,k⟩)
      exact hval ▸ h (I ⟨i,k⟩)
    · intro h j
      simpa using h (I.symm j).1 (I.symm j).2
  rw [MeasurableEquiv.map_apply,hpre,blockMeasure,Measure.pi_pi]
  simp only [W,cube,volume_pi,Measure.restrict_pi_pi,Measure.pi_pi]
  have h := I.prod_comp (fun j => (volume.restrict (Icc (0:ℝ) 1)) (S j))
  rw [Fintype.prod_sigma] at h
  exact h

/-- With the torus coordinates fixed, the integrand may be pulled back from
its individual block chain to the same standard cube for all monomials. -/
theorem integral_common_cube (s : ℕ) {d : ℕ} {P : MvPolynomial (Bool × ℕ) ℚ}
    (hP : IsWeightedHomogeneous (fun v : Bool × ℕ => v.2+1) P d)
    {e : (Bool × ℕ) →₀ ℕ} (he : e ∈ P.support)
    (F : ((Fin s → UnitAddCircle) × BlockPoint e) → ℂ) :
    (∫ z, F z ∂(torusHaar (Fin s)).prod (blockMeasure e)) =
      ∫ z, F (z.1, blocksEquiv (numberCoordinates hP he) z.2)
        ∂(torusHaar (Fin s)).prod (volume.restrict (cube d)) := by
  let E := (MeasurableEquiv.refl (Fin s → UnitAddCircle)).prodCongr (blocksEquiv (numberCoordinates hP he))
  have hE : MeasurePreserving E ((torusHaar (Fin s)).prod (volume.restrict (cube d)))
      ((torusHaar (Fin s)).prod (blockMeasure e)) :=
    (MeasurePreserving.id (torusHaar (Fin s))).prod (measurePreserving_blocksEquiv _)
  exact (hE.integral_comp' F).symm

end
end BinomialPowerSums.HarmonicPeriods
