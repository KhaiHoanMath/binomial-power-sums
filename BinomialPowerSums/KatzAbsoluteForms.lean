import BinomialPowerSums.KatzAbsoluteSections
import BinomialPowerSums.DivisorialAbsoluteStructure
import BinomialPowerSums.DivisorialAffineForms

/-!
# Affine sections of the extended Katz–Oda sequence

The identifications use the unit of sheafification on the algebras
of functions of the given scheme. The relative unit is compared to
sheafification over the parameter field before restricting scalars.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent RelativePeriodAlgebra AffineComparison
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)

abbrev alg (U : X.Opens) := (SchemeForms.regularAlgebras p).obj (op U)
abbrev algRes (i : W ≤ U) := ((SchemeForms.regularAlgebras p).map (homOfLE i).op).hom

instance rational (U : X.Opens) : Algebra ℚ (alg p U) :=
  ((algebraMap K (alg p U)).comp (algebraMap ℚ K)).toAlgebra

private abbrev emb := ComplexShape.embeddingUpNat
private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev J (X : Scheme.{0}) := Opens.grothendieckTopology (TopCat.of X)
private abbrev V := SchemeForms.regularAlgebras p

abbrev relP (q : ℕ) := formPresheaf (V p) q ⋙ res
abbrev absP (q : ℕ) := formPresheaf (V p ⋙ lowerAlgebras ℚ K) q

include hU in
private theorem rel_unit (q : ℕ) : IsIso ((toSheafify (J X) (relP p q)).app (op U)) := by
  have : (J X).PreservesSheafification res := by
    constructor
    intro P Q f h
    change (J X).W (Functor.whiskerRight f res)
    rw [GrothendieckTopology.W_iff_isLocallyBijective] at h ⊢
    refine ⟨⟨fun x y hxy => h.1.equalizerSieve_mem x y hxy⟩,
      ⟨fun y => h.2.imageSieve_mem y⟩⟩
  let P := formPresheaf (V p) q
  let e := sheafifyComposeIso (J X) res P
  have hs := NatTrans.congr_app (sheafComposeIso_inv_fac (J X) res P) (op U)
  have hi : IsIso ((toSheafify (J X) P).app (op U)) :=
    isIso_toSheafify_exterior_affine p hU q
  rw [← hs]
  exact inferInstanceAs (IsIso (res.map ((toSheafify (J X) P).app (op U)) ≫ (e.app (op U)).inv))

include hU in
private theorem abs_unit (q : ℕ) : IsIso ((toSheafify (J X) (absP p q)).app (op U)) := by
  have h := isIso_toSheafify_exterior_affine (absoluteStructure p ℚ) hU q
  rw [DivisorialLog.regularAlgebras_absoluteStructure] at h
  exact h

private abbrev ev (U : X.Opens) :=
  (sheafSections (J X) (ModuleCat.{0} ℚ)).obj (op U)

/-- Relative forms with the canonical algebra structure and the genuine
extended sheaf complex. -/
def relIso (hU : IsAffineOpen U) (q : ℕ) : (relP p q).obj (op U) ≅
    ((sequence p).X₃.X (q : ℤ)).obj.obj (op U) :=
  letI := rel_unit p hU q
  asIso ((toSheafify (J X) (relP p q)).app (op U)) ≪≫
    (ev U).mapIso ((KO p).X₃.extendXIso emb (i := q) rfl).symm

/-- Absolute forms. -/
def absIso (hU : IsAffineOpen U) (q : ℕ) : (absP p q).obj (op U) ≅
    ((sequence p).X₂.X (q : ℤ)).obj.obj (op U) :=
  letI := abs_unit p hU q
  asIso ((toSheafify (J X) (absP p q)).app (op U)) ≪≫
    (ev U).mapIso ((KO p).X₂.extendXIso emb (i := q) rfl).symm

/-- The kernel has a signed shift in its differential. Its underlying
terms are the relative forms one degree lower. -/
def kerIso (hU : IsAffineOpen U) (q : ℕ) : (relP p q).obj (op U) ≅
    ((sequence p).X₁.X ((q : ℤ)+1)).obj.obj (op U) :=
  letI := rel_unit p hU q
  asIso ((toSheafify (J X) (relP p q)).app (op U)) ≪≫
    (ev U).mapIso ((KO p).X₁.extendXIso emb (i := q+1) rfl).symm

abbrev scalar (a : K) := HomologicalComplex.extendMap (scalarRelative (V p) a) emb
abbrev delay := shiftDelayIso (KO p).X₃

theorem neg_sections (F : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ)
    (TopCat.of X)) ℕ) (U : X.Opens) {n : ℤ} (hn : n < 0) :
    Subsingleton (((F.extend emb).X n).obj.obj (op U)) := by
  have : (ev U).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have hz := (ev U).map_isZero (F.isZero_extend_X emb n (fun i => by
    change (i : ℤ) ≠ n
    omega))
  exact ModuleCat.isZero_iff_subsingleton.mp hz

end
end BinomialPowerSums.KatzAbsolute
