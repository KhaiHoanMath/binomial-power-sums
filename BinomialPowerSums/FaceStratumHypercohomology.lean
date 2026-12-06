import BinomialPowerSums.FaceStratumSheafRestriction
import BinomialPowerSums.FaceColumnCohomology
import BinomialPowerSums.DerivedCyclicPeriods
import BinomialPowerSums.ModuleCochainCohomology

/-! # The parameter connection on the de Rham cohomology of a face

The parameter derivation on regular differential forms preserves global
cycles and boundaries. The canonical affine comparison identifies their
quotient with sheaf hypercohomology. The isomorphism from a face column is
horizontal because the map on its representatives is the restriction of
coordinate functions to global regular sections.
-/

namespace BinomialPowerSums.FaceStratumDeRham

open CategoryTheory CategoryTheory.Limits Opposite AffineRegular RelativeTopDeRham
open FaceStratumCech PeriodSubquotient

noncomputable section
universe u
variable {K : Type u} [Field K] [Differential K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
set_option backward.isDefEq.respectTransparency false

private abbrev F := stratumSheafComplex B E
private abbrev C := ((globalSectionsFunctor K (FaceRing B E)).mapHomologicalComplex (.up ℕ)).obj (F B E)
private abbrev δ (i : ℕ) := ((C B E).d i (i+1)).hom
private abbrev sectionEquiv (i : ℕ) : Form B E i ≃ₗ[K] (C B E).X i :=
  ((HomologicalComplex.eval _ _ i).mapIso (stratumGlobalComplexIso B E)).toLinearEquiv

omit [Differential K] in
private theorem sectionEquiv_d (i : ℕ) (x : Form B E i) :
    δ B E i (sectionEquiv B E i x) = sectionEquiv B E (i+1) (d B E i x) := by
  let f := (stratumGlobalComplexIso B E).hom
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm i (i+1))) x
  change δ B E i (sectionEquiv B E i x) = sectionEquiv B E (i+1) (((stratumComplex B E).d i (i+1)).hom x) at h
  have hd : (stratumComplex B E).d i (i+1) = ModuleCat.ofHom (d B E i) := by
    simp only [stratumComplex, CochainComplex.of_d]
  rw [hd] at h
  exact h

private def cycleEquiv (i : ℕ) : LinearMap.ker (d B E i) ≃ₗ[K] LinearMap.ker (δ B E i) where
  toFun x := ⟨sectionEquiv B E i x, (sectionEquiv_d B E i x).trans
    ((congrArg (sectionEquiv B E (i+1)) x.2).trans (map_zero _))⟩
  invFun x := ⟨(sectionEquiv B E i).symm x, by
    apply (sectionEquiv B E (i+1)).injective
    rw [← sectionEquiv_d, LinearEquiv.apply_symm_apply, map_zero]
    exact x.2⟩
  left_inv x := Subtype.ext ((sectionEquiv B E i).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((sectionEquiv B E i).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul _ a x.1)

private def classEquiv (i : ℕ) : LinearCohom (d B E i) (d B E (i+1)) ≃ₗ[K]
    LinearCohom (δ B E i) (δ B E (i+1)) := by
  apply Submodule.Quotient.equiv _ _ (cycleEquiv B E (i+1))
  ext a
  constructor
  · rintro ⟨z,⟨x,hx⟩,rfl⟩
    exact ⟨sectionEquiv B E i x,(sectionEquiv_d B E i x).trans (congrArg _ hx)⟩
  · rintro ⟨x,hx⟩
    refine ⟨(cycleEquiv B E (i+1)).symm a,⟨(sectionEquiv B E i).symm x,?_⟩,
      (cycleEquiv B E (i+1)).apply_symm_apply a⟩
    apply (sectionEquiv B E (i+1)).injective
    change sectionEquiv B E (i+1) (d B E i ((sectionEquiv B E i).symm x)) =
      sectionEquiv B E (i+1) ((sectionEquiv B E (i+1)).symm a.1)
    rw [← sectionEquiv_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hx

private def positiveGlobalIso (i : ℕ) : ModuleCat.of K (LinearCohom (δ B E i) (δ B E (i+1))) ≅
    hypercohomology (stratumSheafComplex B E) (i+1 : ℕ) := by
  let Y := C B E
  let S := Y.sc' i (i+1) (i+2)
  letI := isIso_comparisonOnCohomology_of_principal_acyclic (F B E) (stratumSheafTerm_acyclic B E) ((i+1 : ℕ) : ℤ)
  exact (moduleCatLinearCohomIso S).symm ≪≫ (Y.homologyIsoSc' i (i+1) (i+2) (by simp) (by simp)).symm ≪≫
    (ordinarySectionsCohomologyIso (F B E) (i+1)).symm ≪≫ asIso (comparisonOnCohomology (F B E) (i+1 : ℕ))

private def zeroGlobalIso : ModuleCat.of K (LinearMap.ker (δ B E 0)) ≅
    hypercohomology (stratumSheafComplex B E) 0 := by
  let Y := C B E
  let S := Y.sc' 0 0 1
  have hf : S.f = 0 := Y.shape 0 0 (by decide)
  letI := isIso_comparisonOnCohomology_of_principal_acyclic (F B E) (stratumSheafTerm_acyclic B E) 0
  exact S.moduleCatCyclesIso.symm ≪≫ S.asIsoHomologyπ hf ≪≫
    (Y.homologyIsoSc' 0 0 1 (by simp) (by simp)).symm ≪≫
    (ordinarySectionsCohomologyIso (F B E) 0).symm ≪≫ asIso (comparisonOnCohomology (F B E) 0)

private def globalPositiveConnection (i : ℕ) : Connection K (LinearCohom (δ B E i) (δ B E (i+1))) :=
  cohomologyConnection _ _ _ _ _ (stratumSectionConnection_d B E i ⊤) (stratumSectionConnection_d B E (i+1) ⊤)

private def globalZeroConnection : Connection K (LinearMap.ker (δ B E 0)) :=
  (stratumSectionConnection B E 0 ⊤).restrict _ (stratumSectionConnection_d B E 0 ⊤).ker_stable

/-- Parameter differentiation on the actual absolute sheaf hypercohomology
of the affine face. It acts on global closed forms by differentiating the
coefficients of their regular sections. -/
def stratumHyperConnection : (q : ℕ) → Connection K (hypercohomology (stratumSheafComplex B E) q)
  | 0 => (globalZeroConnection B E).transport (zeroGlobalIso B E).toLinearEquiv
  | i+1 => (globalPositiveConnection B E i).transport (positiveGlobalIso B E i).toLinearEquiv

/-- In positive degree the canonical map is induced on cycles by the chain
isomorphism to global sections, followed by the affine comparison. -/
def stratumPositiveHyperEquiv (i : ℕ) : LinearCohom (d B E i) (d B E (i+1)) ≃ₗ[K]
    hypercohomology (stratumSheafComplex B E) (i+1 : ℕ) :=
  (classEquiv B E i).trans (positiveGlobalIso B E i).toLinearEquiv

/-- Global closed functions give the degree-zero comparison. -/
def stratumZeroHyperEquiv : LinearMap.ker (d B E 0) ≃ₗ[K] hypercohomology (stratumSheafComplex B E) 0 :=
  (cycleEquiv B E 0).trans (zeroGlobalIso B E).toLinearEquiv

theorem stratumPositiveHyperEquiv_horizontal (i : ℕ) :
    (stratumHConnection B E i).Horizontal (stratumHyperConnection B E (i+1))
      (stratumPositiveHyperEquiv B E i).toLinearMap := by
  have hh : (stratumHConnection B E i).Horizontal (globalPositiveConnection B E i) (classEquiv B E i).toLinearMap := by
    intro x
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg (Submodule.mkQ _ : LinearMap.ker (δ B E (i+1)) → _)
      (Subtype.ext (stratumGlobalComplexIso_horizontal B E (i+1) a.1))
  intro x
  exact (congrArg (positiveGlobalIso B E i).toLinearEquiv (hh x)).trans
    ((globalPositiveConnection B E i).transport_horizontal _ (classEquiv B E i x))

theorem stratumZeroHyperEquiv_horizontal :
    (stratumZeroConnection B E).Horizontal (stratumHyperConnection B E 0) (stratumZeroHyperEquiv B E).toLinearMap := by
  intro a
  have h : cycleEquiv B E 0 ((stratumZeroConnection B E).deriv a) =
      (globalZeroConnection B E).deriv (cycleEquiv B E 0 a) := Subtype.ext (stratumGlobalComplexIso_horizontal B E 0 a.1)
  exact (congrArg (zeroGlobalIso B E).toLinearEquiv h).trans
    ((globalZeroConnection B E).transport_horizontal _ (cycleEquiv B E 0 a))

/-- The natural class of a closed global section in positive-degree sheaf
hypercohomology. -/
def stratumGlobalCycleClass (i : ℕ) (x : LinearMap.ker (δ B E (i+1))) :
    hypercohomology (stratumSheafComplex B E) (i+1 : ℕ) :=
  (positiveGlobalIso B E i).toLinearEquiv (Submodule.Quotient.mk x)

/-- If the parameter derivative of a representative differs from a regular
form by an explicit boundary, that form represents the derivative of the
class. Closedness of the new representative follows from this equation. -/
theorem stratumGlobalCycleClass_of_boundary (i : ℕ) (x : LinearMap.ker (δ B E (i+1)))
    (y : (C B E).X (i+1)) (z : (C B E).X i)
    (h : (stratumSectionConnection B E (i+1) ⊤).deriv x.1 = y + δ B E i z) :
    ∃ hy : y ∈ LinearMap.ker (δ B E (i+1)),
      (stratumHyperConnection B E (i+1)).deriv (stratumGlobalCycleClass B E i x) =
        stratumGlobalCycleClass B E i ⟨y,hy⟩ := by
  let w : LinearMap.ker (δ B E (i+1)) :=
    ((stratumSectionConnection B E (i+1) ⊤).restrict _ (stratumSectionConnection_d B E (i+1) ⊤).ker_stable).deriv x
  have hw : w.1 = y + δ B E i z := h
  have hs : δ B E (i+1) (δ B E i z) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((C B E).d_comp_d i (i+1) (i+2))) z
  have hy : y ∈ LinearMap.ker (δ B E (i+1)) := by
    have e := w.2
    change δ B E (i+1) w.1 = 0 at e
    rwa [hw,map_add,hs,add_zero] at e
  refine ⟨hy,?_⟩
  have he : (Submodule.Quotient.mk w : LinearCohom (δ B E i) (δ B E (i+1))) =
      Submodule.Quotient.mk (⟨y,hy⟩ : LinearMap.ker (δ B E (i+1))) := by
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨z,?_⟩
    change δ B E i z = w.1 - y
    rw [hw]
    abel
  exact ((globalPositiveConnection B E i).transport_horizontal (positiveGlobalIso B E i).toLinearEquiv
    (Submodule.Quotient.mk x)).symm.trans (congrArg (positiveGlobalIso B E i).toLinearEquiv he)

/-- The natural class of a regular closed function in degree zero. -/
def stratumGlobalZeroClass (x : LinearMap.ker (δ B E 0)) : hypercohomology (stratumSheafComplex B E) 0 :=
  (zeroGlobalIso B E).toLinearEquiv x

theorem stratumGlobalZeroClass_parameter (x : LinearMap.ker (δ B E 0)) :
    (stratumHyperConnection B E 0).deriv (stratumGlobalZeroClass B E x) =
      stratumGlobalZeroClass B E ((globalZeroConnection B E).deriv x) :=
  ((globalZeroConnection B E).transport_horizontal (zeroGlobalIso B E).toLinearEquiv x).symm

end
end BinomialPowerSums.FaceStratumDeRham
