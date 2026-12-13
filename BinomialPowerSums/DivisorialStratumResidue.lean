import BinomialPowerSums.DivisorialResidueTerms
import BinomialPowerSums.IteratedDegreeDelayMap
import BinomialPowerSums.IteratedDegreeDelayFunctor
import BinomialPowerSums.DeRhamProjectionOnSchemes
import BinomialPowerSums.DivisorialResidueParameter
import BinomialPowerSums.DivisorialAbsoluteChart
import BinomialPowerSums.ClosedStratumSequence
import BinomialPowerSums.IteratedDegreeDelaySequence
import BinomialPowerSums.IteratedDegreeDelaySequenceHom

/-! # The residue morphism at one global intersection

Each projection of the product comparison is a map of complexes. Its
value on an adapted open is the corresponding affine residue component,
also after restriction of scalars. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms UniversalExterior
open BasisSheafification
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
    (p : X ⟶ Spec (.of K)) (U : Opens X) (D : ι → X.IdealSheafData)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (ComponentChart p U V D))
    (w : ℕ) (T : Labels ι (w+1)) (q : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

private abbrev pr := familyProjection p (fun S : Labels ι (w+1) => stratumIdeal D S.1) T
private abbrev target := ClosedForms.directComplex p (stratumIdeal D T.1)

/-- The cochain map to the shifted ordinary de Rham complex of a
single scheme-theoretic intersection. -/
def stratumResidue : gradedSheafComplex p U w ⟶ iteratedDelay (target p D w T) (w+1) :=
  (globalResidueIso p U D h w).hom ≫ iteratedDelayMap (pr p D w T) (w+1)

theorem stratumResidue_f :
    (stratumResidue p U D h w T).f (w+1+q) ≫
        (iteratedDelayXIso (target p D w T) (w+1) q).hom =
      (globalResidueTermIso p U D h w q).hom ≫ (pr p D w T).f q := by
  rw [stratumResidue,HomologicalComplex.comp_f,Category.assoc,iteratedDelayMap_f,
    ← Category.assoc,globalResidueIso_hom_f]

theorem stratumResidue_at {V : X.Opens} (C : ComponentChart p U V D)
    (x : gradeTerm p U w (w+1+q) (op V)) :
    ((stratumResidue p U D h w T).f (w+1+q) ≫
      (iteratedDelayXIso (target p D w T) (w+1) q).hom).hom.app (op V)
        ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
          (gradePresheaf p U w (w+1+q))).app (op V) x) =
        C.strataResidue w q x T := by
  rw [stratumResidue_f]
  exact congrArg (fun z : strataSections p D (w+1) V q => z T)
    (globalResidueTermIso_at p U D h w C q x)

variable (k : Type u) [Field k] [Algebra k K]
private abbrev R := restrictVectorSheaves k K (TopCat.of X)
private abbrev N := (R (K:=K) (X:=X) k).mapHomologicalComplex (.up ℕ)

/-- The same map over a smaller field, with scalar restriction taken
before the signed shift on the target. -/
def lowerStratumResidue :
    (N (K:=K) (X:=X) k).obj (gradedSheafComplex p U w) ⟶ iteratedDelay ((N (K:=K) (X:=X) k).obj (target p D w T)) (w+1) :=
  (N (K:=K) (X:=X) k).map (stratumResidue p U D h w T) ≫
    (mapIteratedDelayIso (R (K:=K) (X:=X) k) (A:=target p D w T) (Iso.refl _) (w+1)).hom

theorem lowerStratumResidue_f :
    (lowerStratumResidue p U D h w T k).f (w+1+q) ≫
        (iteratedDelayXIso ((N (K:=K) (X:=X) k).obj (target p D w T)) (w+1) q).hom =
      (R (K:=K) (X:=X) k).map ((globalResidueTermIso p U D h w q).hom ≫ (pr p D w T).f q) := by
  rw [lowerStratumResidue, HomologicalComplex.comp_f,Category.assoc,
    mapIteratedDelayIso_f]
  change (R (K:=K) (X:=X) k).map _ ≫ (R (K:=K) (X:=X) k).map _ ≫ 𝟙 _ = _
  rw [Category.comp_id,← Functor.map_comp,stratumResidue_f]

/-- On sections of a component chart, restricting scalars preserves the
affine residue and its projection to each labelled intersection. -/
theorem lowerStratumResidue_at {V : X.Opens} (C : ComponentChart p U V D)
    (x : gradeTerm p U w (w+1+q) (op V)) :
    ((lowerStratumResidue p U D h w T k).f (w+1+q) ≫
      (iteratedDelayXIso ((N (K:=K) (X:=X) k).obj (target p D w T)) (w+1) q).hom).hom.app (op V)
        ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
          (gradePresheaf p U w (w+1+q))).app (op V) x) =
        C.strataResidue w q x T := by
  rw [lowerStratumResidue_f]
  exact congrArg (fun z : strataSections p D (w+1) V q => z T)
    (globalResidueTermIso_at p U D h w C q x)

end
end BinomialPowerSums.DivisorialLog

/-! # Poincaré residue intertwines the global Katz–Oda arrows

The local parameter identities on normal symbols extend to an equality
of sheaf maps for each individual closed intersection. Thus one can use
the direct-image sequence of a single stratum without commuting a derived
global sections functor with a product. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ClosedForms
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D))
  (w : ℕ) (T : Labels ι (w+1)) (q : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5500
set_option maxHeartbeats 700000

private abbrev absResidue :=
  stratumResidue (absoluteStructure p ℚ) U D (absolute_component_cover p U D hc) w T
private abbrev absRead := (absResidue p U D hc w T).f (w+1+q) ≫
  (iteratedDelayXIso (ClosedForms.directComplex (absoluteStructure p ℚ) (stratumIdeal D T.1)) (w+1) q).hom
private abbrev relRead := (lowerStratumResidue p U D hc w T ℚ).f (w+1+q) ≫
  (iteratedDelayXIso (lowerComplex p (stratumIdeal D T.1)) (w+1) q).hom

omit [LinearOrder ι] in
include hc in
private theorem on_charts {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) X} {f g : F ⟶ G}
    (hh : ∀ (V : X.Opens) (_ : ComponentChart p U V D) (x : F.obj.obj (op V)),
      f.hom.app (op V) x = g.hom.app (op V) x) : f = g := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext F.obj G (componentChart_isBasis p U D hc)
  intro i
  exact ModuleCat.hom_ext (LinearMap.ext (hh i.val (Classical.choice i.property)))

private theorem scale_at {F G : TopCat.Sheaf (ModuleCat.{0} ℚ) X} (f : F ⟶ G)
    (V : X.Opens) (x : F.obj.obj (op V)) (a : ℤ) :
    (a • f).hom.app (op V) x = a • f.hom.app (op V) x := by
  have h' : (a • f).hom = a • f.hom :=
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{0} ℚ)).map_zsmul
  rw [h', NatTrans.app_zsmul]
  change (a • f.hom.app (op V)).hom x = _
  rw [ModuleCat.hom_zsmul]
  rfl

private abbrev representative {k : Type} [Field k] (f : X ⟶ Spec (.of k)) (U V : X.Opens)
    (w n : ℕ) :=
  (toSheafify (Opens.grothendieckTopology (TopCat.of X)) (gradePresheaf f U w n)).app (op V)

private abbrev relGrade :=
  ((restrictVectorSheaves ℚ K (TopCat.of X)).mapHomologicalComplex (.up ℕ)).obj
    (gradedSheafComplex p U w)

variable (i : degreeDelay (relGrade p U w) ⟶ gradedSheafComplex (absoluteStructure p ℚ) U w)
    (j : gradedSheafComplex (absoluteStructure p ℚ) U w ⟶ relGrade p U w)
    (hi : ∀ (V : X.Opens) (hV : IsAffineOpen (V ⊓ U)) (n : ℕ)
      (x : gradeTerm p U w n (op V)),
      (i.f (n+1)).hom.app (op V) (representative p U V w n x) =
        representative (absoluteStructure p ℚ) U V w (n+1) (gradeInsert p U V hV w n x))
    (hj : ∀ (V : X.Opens) (hV : IsAffineOpen (V ⊓ U)) (n : ℕ)
      (x : gradeTerm (absoluteStructure p ℚ) U w n (op V)),
      (j.f n).hom.app (op V) (representative (absoluteStructure p ℚ) U V w n x) =
        representative p U V w n (gradeProject p U V hV w n x))

include hj in
/-- The projection square for the residue at T, as maps of true sheaves. -/
theorem stratumResidue_project_comm :
    j.f (w+1+q) ≫ relRead p U D hc w T q =
      absRead p U D hc w T q ≫ (ClosedForms.project p (stratumIdeal D T.1)).f q := by
  apply on_charts p U D hc
  intro V C z
  let E := C.absolute
  let ha := absolute_component_cover p U D hc
  obtain ⟨x,rfl⟩ := (gradeUnit_bijective (absoluteStructure p ℚ) U D ha w E q).2 z
  let r := (relRead p U D hc w T q).hom.app (op V)
  let P := sectionProject p (stratumIdeal D T.1) V q
  refine (congrArg r (hj V C.toAdapted.affine_cut (w+1+q) x)).trans ?_
  refine (lowerStratumResidue_at p U D hc w T q ℚ C
    (gradeProject p U V C.toAdapted.affine_cut w (w+1+q) x)).trans ?_
  refine (congrFun (C.strataResidue_project E C.absolute_unitAt w q x) T).trans ?_
  exact congrArg P (stratumResidue_at (absoluteStructure p ℚ) U D ha w T q E x).symm

include hi in
/-- The insertion square for the residue at T, with sign (-1)^(w+1). -/
theorem stratumResidue_insert_comm :
    i.f (w+1+q+1) ≫ absRead p U D hc w T (q+1) =
      (-1:ℤ)^(w+1) • (relRead p U D hc w T q ≫
        (ClosedForms.insert p (stratumIdeal D T.1)).f (q+1)) := by
  apply on_charts p U D hc
  intro V C z
  let E := C.absolute
  let ha := absolute_component_cover p U D hc
  obtain ⟨x,rfl⟩ := (gradeUnit_bijective p U D hc w C q).2 z
  let r := (absRead p U D hc w T (q+1)).hom.app (op V)
  let J := sectionInsert p (stratumIdeal D T.1) V q
  refine (congrArg r (hi V C.toAdapted.affine_cut (w+1+q) x)).trans ?_
  refine (stratumResidue_at (absoluteStructure p ℚ) U D ha w T (q+1) E
    (gradeInsert p U V C.toAdapted.affine_cut w (w+1+q) x)).trans ?_
  refine (congrFun (C.strataResidue_insert E C.absolute_unitAt w q x) T).trans ?_
  refine Eq.trans ?_ (scale_at
    (relRead p U D hc w T q ≫ (ClosedForms.insert p (stratumIdeal D T.1)).f (q+1))
    V (representative p U V w (w+1+q) x) ((-1:ℤ)^(w+1))).symm
  exact congrArg ((-1:ℤ)^(w+1) • ·)
    (congrArg J (lowerStratumResidue_at p U D hc w T q ℚ C x).symm)


/-- Compute the morphism of short complexes from the two unit formulas.
The initial-degree condition follows from the pole-weight bound. -/
def stratumSequenceComparison (hij : i ≫ j = 0) :
    ShortComplex.mk i j hij ⟶
      delayedSequence (ClosedForms.insert p (stratumIdeal D T.1))
        (ClosedForms.project p (stratumIdeal D T.1)) (insert_project p (stratumIdeal D T.1)) (w+1) :=
  delayedSequenceHom (w:=w+1) hij
    (ClosedForms.insert p (stratumIdeal D T.1)) (ClosedForms.project p (stratumIdeal D T.1))
    (delayedSequence (ClosedForms.insert p (stratumIdeal D T.1))
      (ClosedForms.project p (stratumIdeal D T.1)) (insert_project p (stratumIdeal D T.1)) (w+1)).zero
    ((restrictVectorSheaves ℚ K (TopCat.of X)).map_isZero
      (gradedSheafComplex_isZero p U w w (Nat.lt_succ_self _)))
    (lowerStratumResidue p U D hc w T ℚ) (absResidue p U D hc w T)
    (fun n => (stratumResidue_insert_comm p U D hc w T n i hi).trans
      (congrArg ((-1:ℤ)^(w+1) • ·) (Category.assoc _ _ _)))
    (fun n => (stratumResidue_project_comm p U D hc w T n j hj).trans (Category.assoc _ _ _))

end
end BinomialPowerSums.DivisorialLog
