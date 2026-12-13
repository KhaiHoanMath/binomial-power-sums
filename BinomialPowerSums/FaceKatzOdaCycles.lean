import BinomialPowerSums.FaceKatzOdaAction
import BinomialPowerSums.VectorSheafCycleClasses
import BinomialPowerSums.FaceStratumHypercohomology

/-! # The sheaf parameter map on global classes

The explicit kernel and quotient descriptions of cohomology of a face
agree with the categorical cycle class map. Consequently the endomorphism
over ℚ induced by the parameter lift on sheaves agrees with the connection
already defined on the cohomology of the framed complex.
-/

namespace BinomialPowerSums.FaceStratumDeRham
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AffineRegular RelativeTopDeRham
open VectorSheafScalars RelativePeriodAlgebra Opposite FaceStratumCech
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

private abbrev T := PrimeSpectrum.Top (FaceRing B E)
private abbrev F := stratumSheafComplex B E
private abbrev C := globalComplex (F B E)
private abbrev δ (q : ℕ) := ((C B E).d q (q+1)).hom
private abbrev e (q : ℕ) := restrictHyperIso ℚ K (T B E) q (F B E)
private abbrev cls (q : ℕ) := cycleClassMap (F B E) q

private def kerCycles (q : ℕ) :
    ModuleCat.of K (LinearMap.ker (δ B E q)) ≅ (C B E).cycles q :=
  ((C B E).sc' (q-1) q (q+1)).moduleCatCyclesIso.symm ≪≫
    ((C B E).cyclesIsoSc' (q-1) q (q+1) (by cases q <;> simp) (by simp)).symm

private theorem kerCycles_i (q : ℕ) (x : LinearMap.ker (δ B E q)) :
    (C B E).iCycles q ((kerCycles B E q).hom x) = x.1 := by
  let S := (C B E).sc' (q-1) q (q+1)
  have h : (kerCycles B E q).hom ≫ (C B E).iCycles q = S.moduleCatLeftHomologyData.i := by
    rw [kerCycles, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

private theorem kerCycles_class_zero (x : LinearMap.ker (δ B E 0)) :
    cls B E 0 ((kerCycles B E 0).hom x) = stratumGlobalZeroClass B E x := by
  let S := (C B E).sc' 0 0 1
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((C B E).π_homologyIsoSc'_inv 0 0 1 (by simp) (by simp))) (S.moduleCatCyclesIso.inv x)
  exact congrArg (((ordinarySectionsCohomologyIso (F B E) 0).inv ≫
    comparisonOnCohomology (F B E) 0).hom) h.symm

private theorem kerCycles_class_succ (q : ℕ) (x : LinearMap.ker (δ B E (q+1))) :
    cls B E (q+1) ((kerCycles B E (q+1)).hom x) = stratumGlobalCycleClass B E q x := by
  let S := (C B E).sc' q (q+1) (q+2)
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((C B E).π_homologyIsoSc'_inv q (q+1) (q+2) (by simp) (by simp))) (S.moduleCatCyclesIso.inv x)
  have h₂ : S.homologyπ (S.moduleCatCyclesIso.inv x) =
      (moduleCatLinearCohomIso S).inv (Submodule.Quotient.mk x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_π) x
  exact congrArg (((ordinarySectionsCohomologyIso (F B E) (q+1)).inv ≫
    comparisonOnCohomology (F B E) (q+1 : ℕ)).hom)
    (h₁.symm.trans (congrArg ((C B E).homologyIsoSc' q (q+1) (q+2) (by simp) (by simp)).inv h₂))

private def parameterCycle (q : ℕ) (x : LinearMap.ker (δ B E q)) : LinearMap.ker (δ B E q) :=
  ⟨(stratumSectionConnection B E q ⊤).deriv x.1,
    (stratumSectionConnection_d B E q ⊤).ker_stable x.1 x.2⟩

private theorem class_parameter (q : ℕ) (x : LinearMap.ker (δ B E q)) :
    (stratumHyperConnection B E q).deriv (cls B E q ((kerCycles B E q).hom x)) =
      cls B E q ((kerCycles B E q).hom (parameterCycle B E q x)) := by
  cases q with
  | zero =>
    rw [kerCycles_class_zero, kerCycles_class_zero]
    exact stratumGlobalZeroClass_parameter B E x
  | succ q =>
    rw [kerCycles_class_succ, kerCycles_class_succ]
    obtain ⟨_, h⟩ := stratumGlobalCycleClass_of_boundary B E q x
      (parameterCycle B E (q+1) x).1 0 (by rw [map_zero, add_zero]; rfl)
    exact h

/-- The action induced by the lifted cochain map agrees with the original
connection, in every nonnegative degree of the face complex. -/
theorem stratumParameterMap_on_cohomology (q : ℕ) (x : hypercohomology (F B E) q) :
    (hyperFunctor ℚ (T B E) q).map (stratumParameterMap B E) ((e B E q).hom x) =
      (e B E q).hom ((stratumHyperConnection B E q).deriv x) := by
  have := isIso_comparisonOnCohomology_of_principal_acyclic (F B E)
    (stratumSheafTerm_acyclic B E) (q : ℤ)
  have he : Epi (cls B E q) := by
    unfold cls cycleClassMap
    infer_instance
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp he x
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (kerCycles B E q).hom).mp inferInstance x
  rw [class_parameter]
  apply restrictHyperIso_cycleClassMap
  rw [kerCycles_i, kerCycles_i]
  exact stratumParameterMap_apply B E q ⊤ x.1

end
end BinomialPowerSums.FaceStratumDeRham
