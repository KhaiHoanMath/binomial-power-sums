import BinomialPowerSums.KatzAbsoluteAcyclic
import BinomialPowerSums.KatzAbsoluteSections
import BinomialPowerSums.KatzCechRows
import BinomialPowerSums.VectorSheafBoundedCycles

/-!
# Global acyclicity of the relative Čech terms

On a scheme separated over the parameter field, each cell immersion
is affine. On the inverse image of a basis of affine opens, the relative
forms therefore have acyclic principal-cover rows. Higher Ext vanishing
then passes through direct image and the finite product over cells.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AffineRegular AffineCechLifting AffineDirectImage DerivedOpenDirectImage
open VectorSheafScalars KatzCech
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard HasExt.standard AffineComparison.relative_iso
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

section Family
variable {T : TopCat.{0}} {σ : Type} (F : σ → VS T)

private def sheafLimit :
    IsLimit (Fan.mk (VectorSheafFamily.sheaf F) (VectorSheafFamily.proj F)) := by
  refine Fan.IsLimit.mk _ (fun s => VectorSheafFamily.lift F s.proj) ?_ ?_
  · intro s i
    exact VectorSheafFamily.lift_proj F s.proj i
  · intro s m h
    apply VectorSheafFamily.hom_ext
    intro i
    exact (h i).trans (VectorSheafFamily.lift_proj F s.proj i).symm

private theorem acyclic_family [Fintype σ] (h : ∀ i, Acyclic (F i)) :
    Acyclic (VectorSheafFamily.sheaf F) := by
  classical
  have : HasProduct F := ⟨⟨_, sheafLimit F⟩⟩
  have : HasBiproduct F := HasBiproduct.of_hasProduct F
  exact Vanish.ofIso _ (IsLimit.conePointUniqueUpToIso (biproduct.isLimit F) (sheafLimit F))
    (Vanish.sum _ (biproduct.isBilimit F) h)

end Family

section Affine
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsSeparated p]
  {A : CommRingCat.{0}} (j : Spec A ⟶ X) [IsOpenImmersion j]

private abbrev res := j.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℚ)

private theorem on_image (n : ℕ) :
    Acyclic ((direct ℚ j.base).obj ((res j).obj ((KO p).X₃.X n))) := by
  let : IsAffineHom j := IsAffineHom.of_comp j p
  let k (i : X.affineOpens) := (i.2.preimage j).fromSpec
  let P (i : X.affineOpens) := AcyclicOnChart («K» := ℚ) (k i).base (k i).isOpenEmbedding
  have h (i : X.affineOpens) :
      AdaptedClass (eval ((Opens.map j.base).obj i.val)) (P i) := by
    have hi : (k i).isOpenEmbedding.functor.obj ⊤ = (Opens.map j.base).obj i.val :=
      ((k i).image_top_eq_opensRange).trans (i.2.preimage j).opensRange_fromSpec
    rw [← hi]
    exact affineChart_adapted (k i).base (k i).isOpenEmbedding
  refine acyclic_image j.base j.isOpenEmbedding
    (adapted_of_basis j.base X.affineOpens X.isBasis_affineOpens P h)
    principalCoverClass_adapted _ ?_ (principal p j n)
  intro i
  let e := (HomologicalComplex.eval _ _ n).mapIso (asIso
    (ParameterCotangent.openRelative j p))
  exact (affineChart_adapted («K» := ℚ) (k i).base (k i).isOpenEmbedding).ofIso e.symm
    (principal (j ≫ p) (k i) n)

private def inter (U : X.Opens) : X.Opens ⥤ X.Opens where
  obj V := V ⊓ U
  map f := homOfLE (inf_le_inf_right U f.le)

private abbrev onCell {U : X.Opens} (hU : IsAffineOpen U) (F : VS (TopCat.of X)) :=
  (direct ℚ hU.fromSpec.base).obj ((res hU.fromSpec).obj F)

private def cutIso {U : X.Opens} (hU : IsAffineOpen U) (F : VS (TopCat.of X)) :
    (onCell hU F).obj ≅ (inter U).op ⋙ F.obj := by
  let j := hU.fromSpec
  let i : Opens X ⥤ Opens X := Opens.map j.base ⋙ j.isOpenEmbedding.functor
  have hi (V : X.Opens) : i.obj V = (inter U).obj V := by
    change j ''ᵁ (j ⁻¹ᵁ V) = V ⊓ U
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_comm]
  let e : i.op ≅ (inter U).op :=
    NatIso.ofComponents (fun V => eqToIso (congrArg Opposite.op (hi V.unop)))
      (fun _ => Subsingleton.elim _ _)
  exact Functor.isoWhiskerRight e F.obj

private def cut {U : X.Opens} (hU : IsAffineOpen U) (F : VS (TopCat.of X)) :
    VS (TopCat.of X) :=
  ⟨(inter U).op ⋙ F.obj, TopCat.Presheaf.isSheaf_of_iso (cutIso hU F) (onCell hU F).property⟩

private theorem acyclic_cut {U : X.Opens} (hU : IsAffineOpen U) (n : ℤ) :
    Acyclic (cut hU ((sequence p).X₃.X n)) := by
  have ha : Acyclic (onCell hU ((sequence p).X₃.X n)) := by
    let L := res hU.fromSpec ⋙ direct ℚ hU.fromSpec.base
    have : (res hU.fromSpec).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    cases n with
    | ofNat n =>
      exact acyclic_adapted.ofIso (L.mapIso ((KO p).X₃.extendXIso
        ComplexShape.embeddingUpNat (i := n) rfl)).symm (on_image p hU.fromSpec n)
    | negSucc n =>
      have hz := (KO p).X₃.isZero_extend_X ComplexShape.embeddingUpNat (Int.negSucc n)
        (fun i => by change (i : ℤ) ≠ _; omega)
      exact acyclic_adapted.injectives _ (L.map_isZero hz).injective
  exact acyclic_adapted.ofIso (ObjectProperty.isoMk _ (cutIso hU _)) ha

variable {σ : Type} [Fintype σ] (U : σ → Opens X)

/-- Products of the restricted relative forms on all nonempty cells of a
finite affine covering compute their own derived global sections. -/
theorem acyclic_term (h : ∀ s : Cell σ, IsAffineOpen (X := X) (meet U s)) (n : ℤ) :
    Acyclic (term U (sequence p).X₃ n) := by
  classical
  exact acyclic_family (fun s : Cell σ => cut (h s) ((sequence p).X₃.X (n - deg s)))
    (fun s => acyclic_cut p (h s) _)

end Affine

section Comparison
variable {X : TopCat.{0}} (C : CochainComplex.Plus (VS X)) [C.obj.IsStrictlyGE 0]

private instance : PreservesFiniteLimits (sections ℚ X) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ (ModuleCat ℚ) ⋙
    (evaluation _ _).obj (Opposite.op ⊤)))

/-- Canonical comparison in all integer degrees for a nonnegative
complex of acyclic vector sheaves. -/
theorem comparison_iso (h : ∀ n, Acyclic (C.obj.X n)) (q : ℤ) :
    IsIso ((VectorSheafScalars.comparison ℚ X q).app C) := by
  obtain ⟨I,hI,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective (C := VS X) C 0
  let J := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have : J.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have : ∀ n, Injective (J.obj.X n) := fun n => (I.obj.X n).2
  have hj (n : ℤ) : Acyclic (J.obj.X n) := acyclic_adapted.injectives _ (I.obj.X n).2
  have hq := acyclic_adapted.quasiIso_map (V := C.obj) (W := J.obj) i.hom hi h hj
  have : IsIso ((VectorSheafScalars.ordinary ℚ X q).map i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq.quasiIsoAt q)
  have : IsIso ((derived ℚ X q).map i) := derived_inverts ℚ X q i hi
  have : IsIso ((VectorSheafScalars.comparison ℚ X q).app J) := comparison_isIso ℚ X q J
  apply (isIso_comp_right_iff _ ((derived ℚ X q).map i)).mp
  rw [← (VectorSheafScalars.comparison ℚ X q).naturality i]
  infer_instance

end Comparison
end
end BinomialPowerSums.KatzAbsolute
