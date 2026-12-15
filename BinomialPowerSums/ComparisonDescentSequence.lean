import BinomialPowerSums.ComparisonDescentKernel
import BinomialPowerSums.DivisorialOpenSequence

/-! # The inverse comparison on the Katz–Oda sequence -/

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
open DivisorialLog.RingComplex
variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
  (p : X ⟶ Spec (.of K))
private abbrev V := SchemeForms.regularAlgebras p
private abbrev W := SchemeForms.regularAlgebras (j ≫ p)
private abbrev P := pullComplex j ℚ
private abbrev Φ := j.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℚ)
private abbrev ρ := openRelative j p
private abbrev τ := openAbsolute j p

theorem relative_iso : IsIso (openRelative j p) := by
  unfold openRelative
  infer_instance

theorem absolute_iso : IsIso (openAbsolute j p) := by
  unfold openAbsolute
  infer_instance

attribute [local instance] relative_iso absolute_iso

private instance phi_additive : (Φ j).Additive := ⟨rfl⟩

private theorem invert_square {C : Type*} [Category* C] {A B D E : C}
    (x : A ⟶ B) (y : D ⟶ E) [IsIso x] [IsIso y]
    {f : A ⟶ D} {g : B ⟶ E} (h : x ≫ g = f ≫ y) :
    inv x ≫ f = g ≫ inv y := by
  apply (cancel_epi x).mp
  rw [IsIso.hom_inv_id_assoc,← Category.assoc,h,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

def pulledSequence :
    katzOdaSequence (W j p) ⟶ (katzOdaSequence (V p)).map (P j) :=
  ShortComplex.homMk (delayIntoImage (Φ j) (inv (ρ j p)))
    (inv (τ j p)) (inv (ρ j p)) (by
      apply HomologicalComplex.hom_ext
      intro n
      cases n with
      | zero => exact (Limits.isZero_zero _).eq_of_src _ _
      | succ n =>
        change (inv (ρ j p)).f n ≫ (Φ j).map ((katzOdaSequence (V p)).f.f (n+1)) =
          (katzOdaSequence (W j p)).f.f (n+1) ≫ (inv (τ j p)).f (n+1)
        rw [HomologicalComplex.Hom.inv_f_apply,HomologicalComplex.Hom.inv_f_apply]
        exact invert_square _ _ (openRelative_dz j p n)) (by
      apply invert_square (τ j p) (ρ j p)
      apply HomologicalComplex.hom_ext
      intro n
      exact openAbsolute_proj j p n)

theorem scalar_commutes (a : K) :
    scalarRelative (W j p) a ≫ (pulledSequence j p).τ₃ =
      (pulledSequence j p).τ₃ ≫ (P j).map (scalarRelative (V p) a) := by
  change _ ≫ inv (ρ j p) = inv (ρ j p) ≫ _
  symm
  apply invert_square (ρ j p) (ρ j p)
  let e := relativeOverBaseIso (k:=ℚ) (W j p)
  let R := (restrictVectorSheaves ℚ K (TopCat.of Y)).mapHomologicalComplex (.up ℕ)
  apply (cancel_mono e.hom).mp
  unfold ρ
  rw [Category.assoc,scalarRelative_iso_hom,← Category.assoc,
    Category.assoc ((P j).map (scalarRelative (V p) a)),openRelative_scalar,
    ← Category.assoc ((P j).map (scalarRelative (V p) a)),← Functor.map_comp,
    scalarRelative_iso_hom,Functor.map_comp]
  let B := (restrictVectorSheaves ℚ K (TopCat.of X)).mapHomologicalComplex (.up ℕ)
  have he : (P j).map (B.map (a • 𝟙 (sheafDeRhamComplex p))) =
      R.map (a • 𝟙 ((pullComplex j K).obj (sheafDeRhamComplex p))) := rfl
  simp only [Category.assoc]
  rw [he,← R.map_comp,← R.map_comp]
  have hs : (deRhamOpenIso p j).hom ≫ (a • 𝟙 (sheafDeRhamComplex (j ≫ p))) =
      (a • 𝟙 ((pullComplex j K).obj (sheafDeRhamComplex p))) ≫ (deRhamOpenIso p j).hom := by
    apply HomologicalComplex.hom_ext
    intro n
    change (deRhamOpenIso p j).hom.f n ≫ (a • 𝟙 _) =
      (a • 𝟙 _) ≫ (deRhamOpenIso p j).hom.f n
    rw [Linear.comp_smul,Linear.smul_comp,Category.id_comp,Category.comp_id]
  erw [hs]

end
end BinomialPowerSums.AffineComparison
