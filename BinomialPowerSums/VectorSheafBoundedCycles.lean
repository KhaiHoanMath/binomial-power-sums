import BinomialPowerSums.VectorSheafDerivedScalars

/-! # Cycles and restriction of scalars on bounded-below complexes

For a global cocycle of a sheaf complex the scalar comparison takes
its class to the class of the same cocycle. This holds without any
acyclicity hypothesis. In particular, maps defined only over the smaller
field can be evaluated on such classes.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory DerivedOpenDirectImage UniversalExterior
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K] {T : TopCat.{u}} (C : CochainComplex.Plus (Sh K T)) (q : ℤ)

/-- The complex of global sections, in integer degrees. -/
abbrev sectionsZ := ((sections K T).mapHomologicalComplex (.up ℤ)).obj C.obj

/-- The map from global cocycles to hypercohomology. -/
def classZ : (sectionsZ C).cycles q ⟶ (derived K T q).obj C :=
  (sectionsZ C).homologyπ q ≫ (comparison K T q).app C

variable (k : Type u) [Field k] [Algebra k K]
private abbrev rest := ModuleCat.restrictScalars.{u} (algebraMap k K)
private abbrev R := restrictVectorSheaves.{u,u} k K T

/-- Forgetting the larger scalar field on global cycles. -/
def restrictCycles :
    (rest (K := K) k).obj ((sectionsZ C).cycles q) ≅
      (sectionsZ ((R (T := T) k).mapCochainComplexPlus.obj C)).cycles q :=
  (((sectionsZ C).sc q).mapCyclesIso (rest k)).symm

theorem restrictCycles_i :
    (restrictCycles C q k).hom ≫
        (sectionsZ ((R (T := T) k).mapCochainComplexPlus.obj C)).iCycles q =
      (rest (K := K) k).map ((sectionsZ C).iCycles q) := by
  let S := (sectionsZ C).sc q
  let F := rest (K := K) k
  change (S.mapCyclesIso F).inv ≫ (S.map F).iCycles = F.map S.iCycles
  rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]

private theorem restrictCycles_π :
    (rest (K := K) k).map ((sectionsZ C).homologyπ q) ≫ (ordinaryRestriction k K T q).hom.app C =
      (restrictCycles C q k).hom ≫
        (sectionsZ ((R (T := T) k).mapCochainComplexPlus.obj C)).homologyπ q :=
  by
    let S := (sectionsZ C).sc q
    let F := rest (K := K) k
    let h := S.homologyData.left
    change F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ
    rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
    rw [← F.map_comp_assoc, h.homologyπ_comp_homologyIso_hom, F.map_comp, Category.assoc]
    exact congrArg (F.map h.cyclesIso.hom ≫ ·) ((h.map F).π_comp_homologyIso_inv)

/-- The ordinary-to-derived comparison is compatible with restriction
of scalars on cocycles. -/
theorem restrictCycles_classZ :
    (rest (K := K) k).map (classZ C q) ≫ (derivedRestriction k K T q).hom.app C =
      (restrictCycles C q k).hom ≫ classZ ((R (T := T) k).mapCochainComplexPlus.obj C) q := by
  have h : (rest (K := K) k).map ((comparison K T q).app C) ≫ (derivedRestriction k K T q).hom.app C =
      (ordinaryRestriction k K T q).hom.app C ≫
        (comparison k T q).app ((R (T := T) k).mapCochainComplexPlus.obj C) :=
    NatTrans.congr_app (derivedRestriction_fac k K T q) C
  rw [classZ, classZ, Functor.map_comp, Category.assoc, h, ← Category.assoc,
    restrictCycles_π, Category.assoc]

variable (D : CochainComplex.Plus (Sh K T))
  (φ : (R (T := T) k).mapCochainComplexPlus.obj C ⟶ (R (T := T) k).mapCochainComplexPlus.obj D)

private abbrev φΓ :=
  ((sections k T).mapHomologicalComplex (.up ℤ)).map φ.hom

private theorem restrictCycles_map (x : (sectionsZ C).cycles q) (y : (sectionsZ D).cycles q)
    (h : (φΓ C k D φ).f q ((sectionsZ C).iCycles q x) = (sectionsZ D).iCycles q y) :
    HomologicalComplex.cyclesMap (φΓ C k D φ) q ((restrictCycles C q k).hom x) =
      (restrictCycles D q k).hom y := by
  let J := (R (K := K) (T := T) k).mapCochainComplexPlus.obj D
  apply (ModuleCat.mono_iff_injective ((sectionsZ J).iCycles q)).mp inferInstance
  have hi := HomologicalComplex.cyclesMap_i (φΓ C k D φ) q
  change ((restrictCycles C q k).hom ≫ HomologicalComplex.cyclesMap (φΓ C k D φ) q ≫
      (sectionsZ J).iCycles q) x =
    ((restrictCycles D q k).hom ≫ (sectionsZ J).iCycles q) y
  erw [hi, ← Category.assoc, restrictCycles_i, restrictCycles_i]
  exact h

private theorem classZ_natural {A B : CochainComplex.Plus (Sh K T)} (f : A ⟶ B) :
    classZ A q ≫ (derived K T q).map f =
      HomologicalComplex.cyclesMap (((sections K T).mapHomologicalComplex (.up ℤ)).map f.hom) q ≫
        classZ B q := by
  rw [classZ, classZ, Category.assoc, ← (comparison K T q).naturality, ← Category.assoc]
  exact congrArg (· ≫ (comparison K T q).app B)
    (HomologicalComplex.homologyπ_naturality _ _)

/-- For a map defined over k, if two K-cocycles match as sections over
k then their derived classes match under the scalar comparison. -/
theorem derivedRestriction_classZ (x : (sectionsZ C).cycles q) (y : (sectionsZ D).cycles q)
    (h : (φΓ C k D φ).f q ((sectionsZ C).iCycles q x) = (sectionsZ D).iCycles q y) :
    (derived k T q).map φ ((derivedRestriction k K T q).hom.app C (classZ C q x)) =
      (derivedRestriction k K T q).hom.app D (classZ D q y) := by
  change (((rest (K := K) k).map (classZ C q) ≫ (derivedRestriction k K T q).hom.app C) ≫
    (derived k T q).map φ) x =
    ((rest (K := K) k).map (classZ D q) ≫ (derivedRestriction k K T q).hom.app D) y
  rw [restrictCycles_classZ, restrictCycles_classZ, Category.assoc, classZ_natural]
  exact congrArg (fun z => classZ ((R (K := K) (T := T) k).mapCochainComplexPlus.obj D) q z)
    (restrictCycles_map C q k D φ x y h)

end
end BinomialPowerSums.VectorSheafScalars
