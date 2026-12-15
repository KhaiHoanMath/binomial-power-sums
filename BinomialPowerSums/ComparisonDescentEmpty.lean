import BinomialPowerSums.ComparisonDescentKernel
import BinomialPowerSums.MiddleDescentDegrees

/-! # No constituent on the empty scheme -/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open CategoryTheory.Limits DerivedOpenDirectImage VectorSheafScalars

private theorem empty_sections {T : TopCat.{0}} [IsEmpty T] (F : Sh K T) :
    IsZero ((sections K T).obj F) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  apply TopCat.Sheaf.eq_of_locally_eq' F (fun _ : Empty => ⊥) ⊤
    (fun _ => homOfLE bot_le)
  · intro a
    exact isEmptyElim a
  · intro i
    exact isEmptyElim i

theorem empty_cohomology {X : Scheme.{0}} [IsEmpty X] (p : X ⟶ Spec (.of K)) (q : ℤ) :
    IsZero (Coh p q) := by
  let T := TopCat.of X
  let F := (extendNonnegative (Sh K T)).obj (sheafDeRhamComplex p)
  have : F.obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE
      ((sheafDeRhamComplex p).extend ComplexShape.embeddingUpNat) 0)
  obtain ⟨I,_,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective F 0
  let J := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have h (n : ℤ) : Injective (J.obj.X n) := (I.obj.X n).property
  have hJ := comparison_isIso K T q J
  have hd : IsIso ((derived K T q).map i) := derived_inverts K T q i hi
  have hn : IsZero ((VectorSheafScalars.ordinary K T q).obj J) :=
    ShortComplex.isZero_homology_of_isZero_X₂ ((sectionsZ J).sc q) (empty_sections (J.obj.X q))
  exact IsZero.of_iso hn ((asIso ((derived K T q).map i)) ≪≫
    (asIso ((comparison K T q).app J)).symm)

end
end BinomialPowerSums.AffineComparison
