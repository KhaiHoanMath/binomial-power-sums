import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.QuasiIso

/-! # Stalkwise comparison of complexes of vector sheaves

For a comparison of logarithmic or residue complexes the maps on different
charts must first be glued. For an actual morphism of complexes of sheaves,
isomorphism on cohomology may then be checked stalk by stalk, in each degree.
-/

namespace BinomialPowerSums.StratumStalk
open CategoryTheory TopCat HomologicalComplex
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
local notation "Sh" => TopCat.Sheaf (ModuleCat K) X

abbrev stalk (x : X) : Sh ⥤ ModuleCat.{u} K :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x

theorem short_quasiIso_iff {S T : ShortComplex Sh} (f : S ⟶ T) :
    ShortComplex.QuasiIso f ↔ ∀ x : X, ShortComplex.QuasiIso ((stalk x).mapShortComplex.map f) := by
  constructor
  · intro h x
    infer_instance
  · intro h
    let γ : ShortComplex.LeftHomologyMapData f S.leftHomologyData T.leftHomologyData := default
    rw [γ.quasiIso_iff, TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro x
    have hx := h x
    rw [(γ.map (stalk x)).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH] at hx
    exact hx

theorem quasiIsoAt_iff_stalk {ι : Type*} {c : ComplexShape ι} {F G : HomologicalComplex Sh c}
    (f : F ⟶ G) (i : ι) :
    QuasiIsoAt f i ↔ ∀ x : X, QuasiIsoAt (((stalk x).mapHomologicalComplex c).map f) i := by
  simp only [quasiIsoAt_iff]
  exact short_quasiIso_iff ((shortComplexFunctor Sh c i).map f)

theorem quasiIso_iff_stalk {ι : Type*} {c : ComplexShape ι} {F G : HomologicalComplex Sh c}
    (f : F ⟶ G) : QuasiIso f ↔ ∀ x : X, QuasiIso (((stalk x).mapHomologicalComplex c).map f) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_stalk f]
  exact forall_comm

end
end BinomialPowerSums.StratumStalk
