import BinomialPowerSums.KatzOdaPresheafIso
import BinomialPowerSums.DivisorialRingUnit

/-! # Restriction of the absolute and relative sequence to an open subscheme

The sheafification comparisons for extension along an open inclusion
commute with projection to relative forms and insertion of dz. We check
scalar restriction by precomposing with the sheafification unit.
-/

namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
open DivisorialLog.RingComplex DerivedBoundary
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]

private abbrev J (X : Scheme.{0}) := Opens.grothendieckTopology (TopCat.of X)
private abbrev Sh (k : Type) [Field k] (T : Scheme.{0}) :=
  presheafToSheaf (J T) (ModuleCat.{0} k)
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev e (k : Type) [Field k] :=
  j.opensFunctor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} k) (J Y) (J X)
private abbrev pull (k : Type) [Field k] := j.isOpenEmbedding.sheafPullback (ModuleCat.{0} k)
private abbrev R (X : Scheme.{0}) := restrictVectorSheaves ℚ K (TopCat.of X)
private abbrev scalarCmp (X : Scheme.{0}) := sheafComposeNatTrans (J X) res
  (sheafificationAdjunction (J X) (ModuleCat K)) (sheafificationAdjunction (J X) (ModuleCat ℚ))


private theorem scalar_fac {T : Scheme.{0}} (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{0} K) :
    toSheafify (J T) (P ⋙ res) ≫ ((scalarCmp T).app P).hom =
      Functor.whiskerRight (toSheafify (J T) P) res :=
  sheafComposeNatTrans_fac (J T) res (sheafificationAdjunction (J T) (ModuleCat K))
    (sheafificationAdjunction (J T) (ModuleCat ℚ)) P

private theorem open_fac (k : Type) [Field k] (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) :
    toSheafify (J Y) (j.opensFunctor.op ⋙ P) ≫ ((e j k).hom.app P).hom =
      Functor.whiskerLeft j.opensFunctor.op (toSheafify (J X) P) :=
  j.opensFunctor.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{0} k) (J Y) (J X) P

private theorem scalar_open (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} K) :
    (e j ℚ).hom.app (P ⋙ res) ≫ (pull j ℚ).map ((scalarCmp X).app P) =
      (scalarCmp Y).app (j.opensFunctor.op ⋙ P) ≫ (R Y).map ((e j K).hom.app P) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext (J Y) _ _ ((pull j ℚ).obj ((R X).obj ((Sh K X).obj P))).property
  change toSheafify (J Y) (j.opensFunctor.op ⋙ P ⋙ res) ≫ ((e j ℚ).hom.app (P ⋙ res)).hom ≫
      Functor.whiskerLeft j.opensFunctor.op ((scalarCmp X).app P).hom =
    toSheafify (J Y) ((j.opensFunctor.op ⋙ P) ⋙ res) ≫
      ((scalarCmp Y).app (j.opensFunctor.op ⋙ P)).hom ≫ Functor.whiskerRight ((e j K).hom.app P).hom res
  rw [← Category.assoc, open_fac, ← Functor.whiskerLeft_comp, scalar_fac,
    ← Category.assoc, scalar_fac, ← Functor.whiskerRight_comp, open_fac]
  rfl


variable (p : X ⟶ Spec (.of K))
private abbrev V := SchemeForms.regularAlgebras p
private abbrev W := j.opensFunctor.op ⋙ V p
private abbrev rel (A : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) := relativeOverBase (k:=ℚ) A
private abbrev rIso (A : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) := relativeOverBaseIso (k:=ℚ) A
private abbrev low (A : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) := A ⋙ lowerAlgebras ℚ K
private abbrev resC (T : Scheme) := (R T).mapHomologicalComplex (.up ℕ)

private def relOpen :
    (pullComplex j ℚ).obj (rel (V p)) ≅ rel (W j p) :=
  (pullComplex j ℚ).mapIso (rIso (V p)) ≪≫
    (resC Y).mapIso (openPullbackComplexIso p j).symm ≪≫ (rIso (W j p)).symm

private theorem relOpen_inv (n : ℕ) :
    (relOpen j p).inv.f n = (e j ℚ).hom.app (formPresheaf (V p) n ⋙ res) := by
  let P := formPresheaf (V p) n
  apply (cancel_mono (((pullComplex j ℚ).mapIso (rIso (V p))).hom.f n)).mp
  rw [← HomologicalComplex.comp_f]
  have he : (relOpen j p).inv ≫ ((pullComplex j ℚ).mapIso (rIso (V p))).hom =
      (rIso (W j p)).hom ≫ (resC Y).map (openPullbackComplexIso p j).hom := by
    simp only [relOpen, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [he, HomologicalComplex.comp_f]
  exact (scalar_open j P).symm


private def absOpen :
    (pullComplex j ℚ).obj (fromAlgebraPresheaf (low (V p))) ≅
      fromAlgebraPresheaf (low (W j p)) := by
  symm
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (e j ℚ).app (formPresheaf (low (V p)) n)) ?_
  rintro n i rfl
  rw [Functor.mapHomologicalComplex_obj_d]
  simp only [fromAlgebraPresheaf_d]
  exact ((e j ℚ).hom.naturality (presheafDifferential (low (V p)) n)).symm

private theorem relOpen_proj_inv (n : ℕ) :
    (absOpen j p).inv.f n ≫ (pull j ℚ).map ((katzOdaSequence (V p)).g.f n) =
      (katzOdaSequence (W j p)).g.f n ≫ (relOpen j p).inv.f n := by
  rw [relOpen_inv]
  exact ((e j ℚ).hom.naturality
    (Functor.whiskerLeft (V p) (baseProjectionNat (k:=ℚ) n))).symm

private theorem relOpen_dz_inv (n : ℕ) :
    (relOpen j p).inv.f n ≫ (pull j ℚ).map ((katzOdaSequence (V p)).f.f (n+1)) =
      (katzOdaSequence (W j p)).f.f (n+1) ≫ (absOpen j p).inv.f (n+1) := by
  rw [relOpen_inv]
  exact ((e j ℚ).hom.naturality (Functor.whiskerLeft (V p) (wedgeDzNat n))).symm


private theorem reverse_square {C : Type*} [Category* C] {A B D E : C}
    (i : A ≅ B) (k : D ≅ E) (u : A ⟶ D) (v : B ⟶ E)
    (h : i.inv ≫ u = v ≫ k.inv) :
    i.hom ≫ v = u ≫ k.hom := by
  apply (cancel_epi i.inv).mp
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private abbrev inY := SchemeForms.regularAlgebras (j ≫ p)
private abbrev transportY := (katzOdaSequenceIso (regularAlgebrasOpenIso p j)).hom

/-- Comparison of absolute de Rham complexes on the open. -/
def openAbsolute :
    (pullComplex j ℚ).obj (fromAlgebraPresheaf (low (V p))) ⟶
      fromAlgebraPresheaf (low (inY j p)) :=
  (absOpen j p).hom ≫ (transportY j p).τ₂

/-- Comparison of the relative terms as complexes over ℚ. -/
def openRelative :
    (pullComplex j ℚ).obj (rel (V p)) ⟶ rel (inY j p) :=
  (relOpen j p).hom ≫ (transportY j p).τ₃

theorem openRelative_scalar :
    openRelative j p ≫ (rIso (inY j p)).hom =
      (pullComplex j ℚ).map (rIso (V p)).hom ≫ (resC Y).map (deRhamOpenIso p j).hom := by
  let F := (resC Y).map (algebraPresheafComplexIso (regularAlgebrasOpenIso p j)).hom
  have h : (transportY j p).τ₃ = (rIso (W j p)).hom ≫ F ≫ (rIso (inY j p)).inv := rfl
  unfold openRelative
  rw [h, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  simp only [relOpen, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    deRhamOpenIso, Functor.map_comp]
  rfl


/-- The restriction square for projection. -/
theorem openAbsolute_proj (n : ℕ) :
    (openAbsolute j p).f n ≫ (katzOdaSequence (inY j p)).g.f n =
      (pull j ℚ).map ((katzOdaSequence (V p)).g.f n) ≫ (openRelative j p).f n := by
  have h := reverse_square (((HomologicalComplex.eval _ _ n).mapIso (absOpen j p)))
    (((HomologicalComplex.eval _ _ n).mapIso (relOpen j p))) _ _ (relOpen_proj_inv j p n)
  have h₁ : (absOpen j p).hom.f n ≫ (katzOdaSequence (W j p)).g.f n =
      (pull j ℚ).map ((katzOdaSequence (V p)).g.f n) ≫ (relOpen j p).hom.f n := h
  have h₂ : (transportY j p).τ₂.f n ≫ (katzOdaSequence (inY j p)).g.f n =
      (katzOdaSequence (W j p)).g.f n ≫ (transportY j p).τ₃.f n :=
    congrArg (fun f => HomologicalComplex.Hom.f f n) (transportY j p).comm₂₃
  simp only [openAbsolute, openRelative, HomologicalComplex.comp_f, Category.assoc, h₂]
  rw [← Category.assoc, h₁, Category.assoc]

/-- The restriction square for the left arrow. -/
theorem openRelative_dz (n : ℕ) :
    (openRelative j p).f n ≫ (katzOdaSequence (inY j p)).f.f (n+1) =
      (pull j ℚ).map ((katzOdaSequence (V p)).f.f (n+1)) ≫ (openAbsolute j p).f (n+1) := by
  have h := reverse_square (((HomologicalComplex.eval _ _ n).mapIso (relOpen j p)))
    (((HomologicalComplex.eval _ _ (n+1)).mapIso (absOpen j p))) _ _ (relOpen_dz_inv j p n)
  have h₁ : (relOpen j p).hom.f n ≫ (katzOdaSequence (W j p)).f.f (n+1) =
      (pull j ℚ).map ((katzOdaSequence (V p)).f.f (n+1)) ≫ (absOpen j p).hom.f (n+1) := h
  have h₂ : (transportY j p).τ₃.f n ≫ (katzOdaSequence (inY j p)).f.f (n+1) =
      (katzOdaSequence (W j p)).f.f (n+1) ≫ (transportY j p).τ₂.f (n+1) :=
    congrArg (fun f => HomologicalComplex.Hom.f f (n+1)) (transportY j p).comm₁₂
  simp only [openAbsolute, openRelative, HomologicalComplex.comp_f, Category.assoc, h₂]
  rw [← Category.assoc, h₁, Category.assoc]

end
end BinomialPowerSums.ParameterCotangent
