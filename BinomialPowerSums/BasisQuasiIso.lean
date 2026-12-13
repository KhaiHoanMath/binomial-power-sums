import BinomialPowerSums.BasisExactSheafification
import Mathlib.Algebra.Homology.QuasiIso

/-! # Quasi-isomorphisms after sheafification on a basis

For complexes of presheaves of vector spaces, it suffices to check the map
on cohomology on the members of a topological basis. Evaluation on an open
and sheafification both preserve the homology of short complexes. -/

namespace BinomialPowerSums.BasisSheafification
open CategoryTheory Opposite TopologicalSpace Limits HomologicalComplex
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
variable (hU : Opens.IsBasis (Set.range U))
private abbrev Coeff (K : Type u) [Field K] := ModuleCat.{u} K
local notation "PreK" => (Opens X)ᵒᵖ ⥤ Coeff K
local notation "sheafifyK" => presheafToSheaf (Opens.grothendieckTopology X) (Coeff K)
local notation "atOpen" => evaluation (Opens X)ᵒᵖ (Coeff K)
set_option backward.isDefEq.respectTransparency false
include hU

/-- A basiswise isomorphism of presheaves induces an isomorphism of sheaves. -/
theorem isIso_of_basis {P Q : PreK} (f : P ⟶ Q)
    (h : ∀ i, IsIso (((atOpen).obj (op (U i))).map f)) :
    IsIso ((sheafifyK).map f) := by
  have : Mono ((sheafifyK).map f) := by
    let A := ShortComplex.mk (0 : P ⟶ P) f zero_comp
    apply ((A.map sheafifyK).exact_iff_mono (by simp [A])).1
    apply exact_of_basis U hU A
    intro i
    exact ((A.map ((atOpen).obj (op (U i)))).exact_iff_mono (by simp [A])).2
      (show Mono (((atOpen).obj (op (U i))).map f) from inferInstance)
  have : Epi ((sheafifyK).map f) := by
    let A := ShortComplex.mk f (0 : Q ⟶ Q) comp_zero
    apply ((A.map sheafifyK).exact_iff_epi (by simp [A])).1
    apply exact_of_basis U hU A
    intro i
    exact ((A.map ((atOpen).obj (op (U i)))).exact_iff_epi (by simp [A])).2
      (show Epi (((atOpen).obj (op (U i))).map f) from inferInstance)
  exact isIso_of_mono_of_epi _

theorem shortQuasiIso_of_basis {S T : ShortComplex PreK} (f : S ⟶ T)
    (h : ∀ i, ShortComplex.QuasiIso (((atOpen).obj (op (U i))).mapShortComplex.map f)) :
    ShortComplex.QuasiIso ((sheafifyK).mapShortComplex.map f) := by
  let γ : ShortComplex.LeftHomologyMapData f S.leftHomologyData T.leftHomologyData := default
  apply (γ.quasiIso_map_iff sheafifyK).2
  apply isIso_of_basis U hU
  intro i
  exact (γ.quasiIso_map_iff ((atOpen).obj (op (U i)))).1 (h i)

/-- Sheafification sends a map inducing quasi-isomorphisms on basis opens
to a quasi-isomorphism. No assertion on arbitrary open sections is needed. -/
theorem quasiIso_of_basis {α : Type*} {c : ComplexShape α}
    {C D : HomologicalComplex PreK c} (f : C ⟶ D)
    (h : ∀ i, QuasiIso ((((atOpen).obj (op (U i))).mapHomologicalComplex c).map f)) :
    QuasiIso (((sheafifyK).mapHomologicalComplex c).map f) := by
  constructor
  intro n
  rw [quasiIsoAt_iff]
  apply shortQuasiIso_of_basis U hU ((shortComplexFunctor _ c n).map f)
  intro i
  exact (quasiIsoAt_iff _ n).mp ((quasiIso_iff _).mp (h i) n)

end
end BinomialPowerSums.BasisSheafification
