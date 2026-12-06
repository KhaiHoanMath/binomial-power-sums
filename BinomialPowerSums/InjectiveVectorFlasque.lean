import BinomialPowerSums.InjectiveCech
import Mathlib.Topology.Sheaves.Flasque

namespace BinomialPowerSums.AffineCechLifting
open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {X : TopCat.{u}} {K : Type u} [Field K]

/-- Discontinuous sections extend by zero on arbitrary inclusions of opens. -/
theorem discontinuous_restrict_surjective (T : X → ModuleCat.{u} K) {U V : (Opens X)ᵒᵖ}
    (i : U ⟶ V) : Function.Surjective ((discontinuousSheaf T).presheaf.map i) := by
  classical
  intro a
  let a' : (x : U.unop) → T x := fun x => if hx : (x:X) ∈ V.unop then a ⟨x,hx⟩ else 0
  refine ⟨a',?_⟩
  funext x
  change a' (i.unop x) = a x
  exact dif_pos x.2

/-- The restriction of an injective vector sheaf to a smaller open is surjective. -/
theorem injective_restrict_surjective (F : X.Sheaf (ModuleCat.{u} K)) [Injective F]
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) : Function.Surjective (F.presheaf.map i) := by
  let e := germEmbedding F
  have : Mono e := germEmbedding_mono F
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 F) e
  intro a
  obtain ⟨b,hb⟩ := discontinuous_restrict_surjective (fun x => F.presheaf.stalk x) i (e.hom.app V a)
  refine ⟨r.hom.app U b,?_⟩
  have hn : r.hom.app V ((discontinuousSheaf (fun x => F.presheaf.stalk x)).presheaf.map i b) =
      F.presheaf.map i (r.hom.app U b) := CategoryTheory.congr_fun (r.hom.naturality i) b
  rw [← hn,hb]
  exact CategoryTheory.congr_fun (congrArg (fun q => q.hom.app V) hr) a

/-- Every injective sheaf of vector spaces is flasque. -/
theorem injective_isFlasque (F : X.Sheaf (ModuleCat.{u} K)) [Injective F] :
    TopCat.Sheaf.IsFlasque F where
  epi i := (ModuleCat.epi_iff_surjective _).mpr (injective_restrict_surjective F i)

end
end BinomialPowerSums.AffineCechLifting
