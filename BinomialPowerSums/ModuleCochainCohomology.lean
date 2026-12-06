import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import BinomialPowerSums.FaceCohomologyComparison
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The cohomology of a linear cochain complex

These isomorphisms identify categorical cohomology with the explicit kernel
in degree zero and the quotient of cycles by incoming boundaries in each
positive degree.
-/

namespace BinomialPowerSums
open CategoryTheory Limits HomologicalComplex

noncomputable section
universe u v
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

/-- For the short complex of vector spaces the canonical cohomology object
is the explicit quotient of the cycle subspace by its incoming boundaries. -/
def moduleCatLinearCohomIso (S : ShortComplex (ModuleCat.{v} K)) :
    S.homology ≅ ModuleCat.of K (FaceStratumCech.LinearCohom S.f.hom S.g.hom) := by
  let e := S.moduleCatHomologyIso
  refine e ≪≫ (Submodule.quotEquivOfEq _ _ ?_).toModuleIso
  ext a
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨y, Subtype.ext hy⟩

variable (X : ℕ → ModuleCat.{v} K) (d : ∀ n, X n ⟶ X (n+1))
  (h : ∀ n, d n ≫ d (n+1) = 0)

/-- Cohomology in degree n+1 as cycles modulo boundaries. -/
def moduleCochainPositiveIso (n : ℕ) :
    (CochainComplex.of X d h).homology (n+1) ≅
      ModuleCat.of K (FaceStratumCech.LinearCohom (d n).hom (d (n+1)).hom) := by
  let C := CochainComplex.of X d h
  let S := C.sc' n (n+1) (n+2)
  refine C.homologyIsoSc' _ _ _ (by simp) (by simp) ≪≫ moduleCatLinearCohomIso S ≪≫ ?_
  change ModuleCat.of K (FaceStratumCech.LinearCohom (CochainComplex.of.d X d n (n+1)).hom
    (CochainComplex.of.d X d (n+1) (n+2)).hom) ≅ _
  refine eqToIso ?_
  exact congrArg₂ (fun (a : X n ⟶ X (n+1)) (b : X (n+1) ⟶ X (n+2)) ↦
    ModuleCat.of K (FaceStratumCech.LinearCohom a.hom b.hom))
    (CochainComplex.of_d X d n) (CochainComplex.of_d X d (n+1))

/-- Cohomology in degree zero as the kernel of the first differential. -/
def moduleCochainZeroIso :
    (CochainComplex.of X d h).homology 0 ≅ ModuleCat.of K (LinearMap.ker (d 0).hom) := by
  let C := CochainComplex.of X d h
  let S := C.sc' 0 0 1
  have hf : S.f = 0 := CochainComplex.of_d_ne X d (h := by decide)
  refine C.homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫ (S.asIsoHomologyπ hf).symm ≪≫
    S.moduleCatCyclesIso ≪≫ ?_
  change ModuleCat.of K (LinearMap.ker (CochainComplex.of.d X d 0 1).hom) ≅ _
  refine eqToIso ?_
  exact congrArg (fun g : X 0 ⟶ X 1 ↦ ModuleCat.of K (LinearMap.ker g.hom))
    (CochainComplex.of_d X d 0)

end
end BinomialPowerSums
