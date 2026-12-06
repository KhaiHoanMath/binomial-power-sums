import BinomialPowerSums.InjectiveVectorFlasque
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # The two-open section sequence for an injective vector sheaf

The two restrictions from U ∪ V give the kernel of the difference of
restrictions to U ∩ V. Injectivity of the sheaf makes the restriction
from U onto U ∩ V surjective and hence makes the sequence short exact. -/

namespace BinomialPowerSums.AffineCechLifting
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
noncomputable section
universe u
variable {X : TopCat.{u}} {K : Type u} [Field K] (F : X.Sheaf (ModuleCat.{u} K)) (U V : Opens X)

private theorem twoOpenSquare :
    IsPullback (F.presheaf.map (homOfLE le_sup_left : U ⟶ U⊔V).op)
      (F.presheaf.map (homOfLE le_sup_right : V ⟶ U⊔V).op)
      (F.presheaf.map (homOfLE inf_le_left : U⊓V ⟶ U).op)
      (F.presheaf.map (homOfLE inf_le_right : U⊓V ⟶ V).op) :=
  IsPullback.of_isLimit (F.isLimitPullbackCone U V)

/-- Sections on the union, the biproduct of sections on the opens, and
sections on the intersection, with both restriction maps and their difference. -/
def twoOpenSectionComplex : ShortComplex (ModuleCat.{u} K) := (twoOpenSquare F U V).shortComplex'

/-- The two-open section sequence is short exact for an injective sheaf. -/
theorem twoOpenSection_shortExact [Injective F] : (twoOpenSectionComplex F U V).ShortExact := by
  have : Epi (F.presheaf.map (homOfLE inf_le_left : U⊓V ⟶ U).op) :=
    (ModuleCat.epi_iff_surjective _).mpr (injective_restrict_surjective F _)
  refine ShortComplex.ShortExact.mk' (twoOpenSquare F U V).exact_shortComplex' (twoOpenSquare F U V).mono_shortComplex'_f ?_
  change Epi (biprod.desc (F.presheaf.map (homOfLE inf_le_left : U⊓V ⟶ U).op)
    (-(F.presheaf.map (homOfLE inf_le_right : U⊓V ⟶ V).op)))
  infer_instance

end
end BinomialPowerSums.AffineCechLifting
