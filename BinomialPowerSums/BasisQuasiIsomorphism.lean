import BinomialPowerSums.BasisExactSheafification
import BinomialPowerSums.StratumStalkComparison

/-! # Quasi-isomorphisms on a basis of opens
A map of presheaf complexes which is a quasi-isomorphism on the members
of a topological basis becomes a quasi-isomorphism after sheafification.
Neither presheaf complex needs to satisfy descent on the original basis.
-/
namespace BinomialPowerSums.BasisSheafification
open CategoryTheory TopCat Opposite TopologicalSpace Limits HomologicalComplex
open scoped ZeroObject
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable (hU : Opens.IsBasis (Set.range U))
private abbrev P := (Opens X)ᵒᵖ ⥤ ModuleCat.{u} K
private abbrev S := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)
private abbrev E (i : ι) := (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op (U i))
private instance E_zero (i : ι) : (E (K := K) U i).PreservesZeroMorphisms where map_zero _ _ := rfl
private instance S_zero : (S (K := K) (X := X)).PreservesZeroMorphisms where
  map_zero _ _ := (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)).map_zero _ _

set_option backward.isDefEq.respectTransparency false
include hU

theorem sheafify_isIso_of_basis {A B : P (K := K) (X := X)} (f : A ⟶ B)
    (h : ∀ i, IsIso ((E (K := K) U i).map f)) : IsIso (S.map f) := by
  let L := ShortComplex.mk (0 : A ⟶ A) f zero_comp
  let R := ShortComplex.mk f (0 : B ⟶ B) comp_zero
  have hmono : Mono (S.map f) := ((L.map S).exact_iff_mono (by simp [L])).mp
    (exact_of_basis U hU L (fun i => ((L.map (E (K := K) U i)).exact_iff_mono (by simp [L])).mpr
      (by have := h i; exact inferInstanceAs (Mono ((E (K := K) U i).map f)))))
  have hepi : Epi (S.map f) := ((R.map S).exact_iff_epi (by simp [R])).mp
    (exact_of_basis U hU R (fun i => ((R.map (E (K := K) U i)).exact_iff_epi (by simp [R])).mpr
      (by have := h i; exact inferInstanceAs (Epi ((E (K := K) U i).map f)))))
  exact isIso_of_mono_of_epi _

private theorem short_quasiIso_of_basis {A B : ShortComplex (P (K := K) (X := X))} (f : A ⟶ B)
    (h : ∀ i, ShortComplex.QuasiIso ((E (K := K) U i).mapShortComplex.map f)) :
    ShortComplex.QuasiIso (S.mapShortComplex.map f) := by
  let γ : ShortComplex.LeftHomologyMapData f A.leftHomologyData B.leftHomologyData := default
  rw [(γ.map S).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH]
  apply sheafify_isIso_of_basis U hU
  intro i
  have hx := h i
  rw [(γ.map (E (K := K) U i)).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH] at hx
  exact hx

/-- The sheafified comparison in all degrees from cohomology on the basis. -/
theorem quasiIso_of_basis {α : Type*} {c : ComplexShape α}
    {A B : HomologicalComplex (P (K := K) (X := X)) c} (f : A ⟶ B)
    (h : ∀ i, QuasiIso (((E (K := K) U i).mapHomologicalComplex c).map f)) :
    QuasiIso ((S.mapHomologicalComplex c).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff]
  apply short_quasiIso_of_basis U hU ((shortComplexFunctor _ c n).map f)
  intro i
  exact (quasiIsoAt_iff _ n).mp ((h i).quasiIsoAt n)
end
end BinomialPowerSums.BasisSheafification
