import BinomialPowerSums.BasisSheafificationIso
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! # Exactness after sheafification from a basis of opens

An exact sequence of presheaves on a basis need not remain exact on the
sections of a larger open. Its sheafification is exact: sheafification
commutes with homology and the sheafified homology vanishes on a basis. -/

namespace BinomialPowerSums.BasisSheafification
open CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable (hU : Opens.IsBasis (Set.range U))
private abbrev Pre := (Opens X)ᵒᵖ ⥤ ModuleCat.{u} K
private abbrev Sh := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)
private abbrev ev (i : ι) := (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op (U i))
private instance ev_zero (i : ι) : (ev (K := K) U i).PreservesZeroMorphisms where
  map_zero _ _ := rfl

private instance Sh_zero : (Sh (K := K) (X := X)).PreservesZeroMorphisms where
  map_zero _ _ := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).map_zero _ _

set_option backward.isDefEq.respectTransparency false
include hU

/-- A presheaf that vanishes on a topological basis sheafifies to zero. -/
theorem zero_of_basis (P : Pre (K := K) (X := X)) (h : ∀ i, IsZero (P.obj (op (U i)))) :
    IsZero (Sh.obj P) := by
  let Z : X.Sheaf (ModuleCat K) := 0
  have hz (i : ι) : IsZero (Z.obj.obj (op (U i))) :=
    ((sheafToPresheaf (Opens.grothendieckTopology X) _ ⋙ ev (K := K) U i).map_isZero (isZero_zero _))
  let e : (inducedFunctor U).op ⋙ P ≅ (inducedFunctor U).op ⋙ Z.obj := NatIso.ofComponents (fun i : (InducedCategory (Opens X) U)ᵒᵖ => (h i.unop).iso (hz i.unop))
    (by intro i j f; exact (h i.unop).eq_of_src _ _)
  exact (isZero_zero _).of_iso (iso U hU P Z e)

/-- Exactness on the basis implies exactness of the sheafification. -/
theorem exact_of_basis (T : ShortComplex (Pre (K := K) (X := X)))
    (h : ∀ i, (T.map (ev (K := K) U i)).Exact) : (T.map (Sh (K := K) (X := X))).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine (zero_of_basis U hU T.homology (fun i => ?_)).of_iso (T.mapHomologyIso (Sh (K := K) (X := X)))
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h i)).of_iso (T.mapHomologyIso (ev (K := K) U i)).symm

/-- All three short-exactness assertions can be checked on the same basis. -/
theorem shortExact_of_basis (T : ShortComplex (Pre (K := K) (X := X)))
    (h : ∀ i, (T.map (ev (K := K) U i)).ShortExact) : (T.map (Sh (K := K) (X := X))).ShortExact := by
  refine ShortComplex.ShortExact.mk' (exact_of_basis U hU T (fun i => (h i).exact)) ?_ ?_
  · let A := ShortComplex.mk (0 : T.X₁ ⟶ T.X₁) T.f zero_comp
    apply ((A.map (Sh (K := K) (X := X))).exact_iff_mono (by simp [A])).1
    apply exact_of_basis U hU A
    intro i
    exact ((A.map (ev (K := K) U i)).exact_iff_mono (by simp [A])).2 (h i).mono_f
  · let A := ShortComplex.mk T.g (0 : T.X₃ ⟶ T.X₃) comp_zero
    apply ((A.map (Sh (K := K) (X := X))).exact_iff_epi (by simp [A])).1
    apply exact_of_basis U hU A
    intro i
    exact ((A.map (ev (K := K) U i)).exact_iff_epi (by simp [A])).2 (h i).epi_g

end
end BinomialPowerSums.BasisSheafification
