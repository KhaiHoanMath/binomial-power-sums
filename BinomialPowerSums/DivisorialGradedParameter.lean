import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import BinomialPowerSums.DivisorialRingComparison
import BinomialPowerSums.DivisorialRingPullback
import BinomialPowerSums.DivisorialRingNaturality
import BinomialPowerSums.DivisorialRingExact
import BinomialPowerSums.DivisorialGradedDescent
import BinomialPowerSums.VectorSheafScalars

/-! # The intrinsic weight sequences for the parameter

Transport the logarithmic Katz–Oda sequence from rings to the actual
sheaves on the compactification, retaining the maps in each weight.
The absolute and relative weight inclusions commute with both operators.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior SchemeForms DerivedBoundary
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))
    (h₀ : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V))
    (w : ℕ)

private abbrev R := regularAlgebras p
private abbrev A := absoluteStructure p ℚ
private abbrev D (X : Scheme.{0}) := delay (TopCat.Sheaf (ModuleCat.{0} ℚ) X)

/-- Identify the absolute ring complex with the intrinsic absolute weight. -/
def absoluteWeightIso :
    absolute (R p) U (some w) ≅ weightComplex (A p) U w :=
  (sh ℚ (TopCat.of X)).mapIso
    (pullIso U (some w) (structureAlgebrasBaseIso (k:=ℚ) p).symm) ≪≫
      weightIso (A p) U h₀ w

/-- Identify the relative term after restricting the sheaf scalars. -/
def relativeWeightIso :
    relative (R p) U (some w) ≅ (restrictQ (TopCat.of X)).obj (weightComplex p U w) :=
  relativeIso (R p) U (some w) ≪≫ (restrictQ (TopCat.of X)).mapIso (weightIso p U h w)

/-- Absolute-to-relative projection between actual filtered complexes. -/
def weightProject : weightComplex (absoluteStructure p ℚ) U w ⟶
    (restrictQ (TopCat.of X)).obj (weightComplex p U w) :=
  (absoluteWeightIso p U h₀ w).inv ≫ proj (R p) U (some w) ≫ (relativeWeightIso p U h w).hom

/-- Insertion of dz on the intrinsic logarithmic complexes. -/
def weightInsert :
    degreeDelay ((restrictQ (TopCat.of X)).obj (weightComplex p U w)) ⟶
      weightComplex (absoluteStructure p ℚ) U w :=
  (D X).map (relativeWeightIso p U h w).inv ≫ dz (R p) U (some w) ≫
    (absoluteWeightIso p U h₀ w).hom

theorem weightInsert_project :
    weightInsert p U h h₀ w ≫ weightProject p U h h₀ w = 0 := by
  simp only [weightInsert, weightProject, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (dz _ _ _), show dz (R p) U (some w) ≫ proj (R p) U (some w) = 0
    from (sequence (R p) U (some w)).zero, zero_comp, comp_zero]

def weightSequence := ShortComplex.mk (weightInsert p U h h₀ w) (weightProject p U h h₀ w)
  (weightInsert_project p U h h₀ w)

def weightSequenceIso : sequence (R p) U (some w) ≅ weightSequence p U h h₀ w := by
  refine ShortComplex.isoMk ((D X).mapIso (relativeWeightIso p U h w))
    (absoluteWeightIso p U h₀ w) (relativeWeightIso p U h w) ?_ ?_
  · exact Iso.hom_inv_id_assoc ((D X).mapIso (relativeWeightIso p U h w))
      (dz (R p) U (some w) ≫ (absoluteWeightIso p U h₀ w).hom)
  · change (absoluteWeightIso p U h₀ w).hom ≫ weightProject p U h h₀ w = _
    rw [weightProject, Iso.hom_inv_id_assoc]
    rfl

theorem weightSequence_shortExact : (weightSequence p U h h₀ w).ShortExact :=
  ShortComplex.shortExact_of_iso (weightSequenceIso p U h h₀ w)
    (sequence_shortExact p U (some w) h)

variable {w} {v : ℕ} (hv : v ≤ w)

theorem absoluteWeightIso_transition :
    sheafIncrease (lower (R p)) U (below_weight hv) ≫ (absoluteWeightIso p U h₀ w).hom =
      (absoluteWeightIso p U h₀ v).hom ≫ transition (A p) U hv := by
  unfold absoluteWeightIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, pullIso_increase, Category.assoc,
    weightIso_transition, Category.assoc]

theorem relativeWeightIso_transition :
    relativeIncrease (R p) U (below_weight hv) ≫ (relativeWeightIso p U h w).hom =
      (relativeWeightIso p U h v).hom ≫ (restrictQ (TopCat.of X)).map (transition p U hv) := by
  unfold relativeWeightIso
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, relativeIncrease_iso, Category.assoc,
    Functor.mapIso_hom, ← Functor.map_comp, weightIso_transition, Functor.map_comp,
    Functor.mapIso_hom, Category.assoc]

theorem weightProject_transition :
    transition (A p) U hv ≫ weightProject p U h h₀ w =
      weightProject p U h h₀ v ≫ (restrictQ (TopCat.of X)).map (transition p U hv) := by
  have he : sheafIncrease (lower (R p)) U (below_weight hv) ≫ proj (R p) U (some w) =
      proj (R p) U (some v) ≫ relativeIncrease (R p) U (below_weight hv) :=
    (sequenceIncrease (R p) U (below_weight hv)).comm₂₃
  apply (cancel_epi (absoluteWeightIso p U h₀ v).hom).mp
  rw [← Category.assoc, ← absoluteWeightIso_transition]
  simp only [weightProject, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, he, Category.assoc, relativeWeightIso_transition]

theorem weightInsert_transition :
    delayMap ((restrictQ (TopCat.of X)).map (transition p U hv)) ≫ weightInsert p U h h₀ w =
      weightInsert p U h h₀ v ≫ transition (A p) U hv := by
  have he : (D X).map (relativeIncrease (R p) U (below_weight hv)) ≫ dz (R p) U (some w) =
      dz (R p) U (some v) ≫ sheafIncrease (lower (R p)) U (below_weight hv) :=
    (sequenceIncrease (R p) U (below_weight hv)).comm₁₂
  have hd : (D X).map (relativeWeightIso p U h v).hom ≫
        delayMap ((restrictQ (TopCat.of X)).map (transition p U hv)) =
      (D X).map (relativeIncrease (R p) U (below_weight hv)) ≫
        (D X).map (relativeWeightIso p U h w).hom := by
    have hh := congrArg (D X).map (relativeWeightIso_transition p U h hv)
    rw [Functor.map_comp, Functor.map_comp] at hh
    exact hh.symm
  apply (cancel_epi ((D X).map (relativeWeightIso p U h v).hom)).mp
  rw [← Category.assoc, hd, Category.assoc]
  simp only [weightInsert, Category.assoc, ← Functor.mapIso_hom, ← Functor.mapIso_inv,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc, he, Category.assoc, absoluteWeightIso_transition]

end
end BinomialPowerSums.DivisorialLog.RingComplex

/-! # Katz–Oda maps on the associated graded sheaves

Projection and left wedge with the parameter differential descend
through the two corresponding quotient maps. Both are cochain maps,
with the signed delay on the source of insertion.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open UniversalExterior DerivedBoundary
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))
    (h₀ : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V))
    (w : ℕ)

private abbrev Q (X : Scheme.{0}) := restrictQ (TopCat.of X)

private abbrev ShQ (X : Scheme.{0}) := TopCat.Sheaf (ModuleCat.{0} ℚ) X
private abbrev ChQ (X : Scheme.{0}) := CochainComplex (ShQ X) ℕ

private theorem exactMap {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    (F : C ⥤ B) [F.Additive] [F.PreservesHomology]
    {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact) :
    (S.map (F.mapHomologicalComplex (.up ℕ))).ShortExact := by
  have := Functor.preservesFiniteLimits_of_preservesHomology F
  have := Functor.preservesFiniteColimits_of_preservesHomology F
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).map_of_exact F

theorem restrictGrade_shortExact :
    ((gradeSequence p U w).map (Q X)).ShortExact :=
  exactMap (restrictVectorSheaves.{0,0} ℚ K (TopCat.of X)) (gradeSequence_shortExact p U w)

private abbrev delayedColumn := ((gradeSequence p U w).map (Q X)).map (D X)

private theorem delayedColumn_exact : (delayedColumn p U w).ShortExact :=
  delay_shortExact (C:=ShQ X) (S:=(gradeSequence p U w).map (Q X)) (restrictGrade_shortExact p U w)

/-- Projection on the intrinsic associated graded complexes. -/
def gradedProject :
    gradedSheafComplex (A p) U w ⟶ (Q X).obj (gradedSheafComplex p U w) :=
  through (C:=ChQ X) (S:=gradeSequence (A p) U w) (T := (gradeSequence p U w).map (Q X)) (gradeSequence_shortExact (A p) U w)
    (weightProject p U h h₀ w) (weightProject p U h h₀ (w+1))
    (weightProject_transition p U h h₀ (Nat.le_succ w))

/-- Insertion on the intrinsic associated graded complexes. -/
def gradedInsert : degreeDelay ((Q X).obj (gradedSheafComplex p U w)) ⟶
    gradedSheafComplex (A p) U w :=
  through (C:=ChQ X) (S:=delayedColumn p U w) (T := gradeSequence (A p) U w)
    (delayedColumn_exact p U w)
    (weightInsert p U h h₀ w) (weightInsert p U h h₀ (w+1))
    (weightInsert_transition p U h h₀ (Nat.le_succ w))

theorem gradedProject_fac :
    (gradeSequence (A p) U w).g ≫ gradedProject p U h h₀ w =
      weightProject p U h h₀ (w+1) ≫ (Q X).map (gradeSequence p U w).g :=
  through_fac (C:=ChQ X) (S:=gradeSequence (A p) U w) (T := (gradeSequence p U w).map (Q X)) (gradeSequence_shortExact (A p) U w)
    (weightProject p U h h₀ w) (weightProject p U h h₀ (w+1))
    (weightProject_transition p U h h₀ (Nat.le_succ w))

theorem gradedInsert_fac :
    delayMap ((Q X).map (gradeSequence p U w).g) ≫ gradedInsert p U h h₀ w =
      weightInsert p U h h₀ (w+1) ≫ (gradeSequence (A p) U w).g :=
  through_fac (C:=ChQ X) (S:=delayedColumn p U w) (T := gradeSequence (A p) U w)
    (delayedColumn_exact p U w)
    (weightInsert p U h h₀ w) (weightInsert p U h h₀ (w+1))
    (weightInsert_transition p U h h₀ (Nat.le_succ w))

theorem gradedInsert_project :
    gradedInsert p U h h₀ w ≫ gradedProject p U h h₀ w = 0 := by
  have he : Epi (delayMap ((Q X).map (gradeSequence p U w).g)) :=
    (delayedColumn_exact p U w).epi_g
  apply (cancel_epi (delayMap ((Q X).map (gradeSequence p U w).g))).mp
  rw [← Category.assoc, gradedInsert_fac, Category.assoc, gradedProject_fac,
    ← Category.assoc, weightInsert_project, zero_comp, comp_zero]

/-- The induced short complex on one graded piece. -/
def gradedSequence :=
  ShortComplex.mk (gradedInsert p U h h₀ w) (gradedProject p U h h₀ w)
    (gradedInsert_project p U h h₀ w)

/-- Transition between successive intrinsic Katz–Oda rows. -/
def weightStep : weightSequence p U h h₀ w ⟶ weightSequence p U h h₀ (w+1) :=
  ShortComplex.homMk (delayMap ((Q X).map (transition p U (Nat.le_succ w))))
    (transition (A p) U (Nat.le_succ w)) ((Q X).map (transition p U (Nat.le_succ w)))
    (weightInsert_transition p U h h₀ (Nat.le_succ w))
    (weightProject_transition p U h h₀ (Nat.le_succ w))

/-- The quotient map on the entire Katz–Oda row. -/
def toGraded : weightSequence p U h h₀ (w+1) ⟶ gradedSequence p U h h₀ w :=
  ShortComplex.homMk (delayMap ((Q X).map (gradeSequence p U w).g))
    (gradeSequence (A p) U w).g ((Q X).map (gradeSequence p U w).g)
    (gradedInsert_fac p U h h₀ w) (gradedProject_fac p U h h₀ w)

/-- The graded sequence is short exact by the short exact columns of
the weight filtration and the short exact rows in both adjacent weights. -/
theorem gradedSequence_shortExact : (gradedSequence p U h h₀ w).ShortExact := by
  let S := (gradeSequence p U w).map (Q X)
  exact bottom_shortExact (C:=ChQ X)
    (S:=weightSequence p U h h₀ w) (T:=weightSequence p U h h₀ (w+1))
    (U:=gradedSequence p U h h₀ w) (weightStep p U h h₀ w) (toGraded p U h h₀ w)
    (weightSequence_shortExact p U h h₀ w) (weightSequence_shortExact p U h h₀ (w+1))
    (z₁ := (S.map (D X)).zero) (z₂ := (gradeSequence (A p) U w).zero) (z₃ := S.zero)
    (delayedColumn_exact p U w)
    (gradeSequence_shortExact (A p) U w) (restrictGrade_shortExact p U w)

end
end BinomialPowerSums.DivisorialLog.RingComplex
