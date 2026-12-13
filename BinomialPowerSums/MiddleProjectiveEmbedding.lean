import BinomialPowerSums.ProjectivePolynomialSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Projective space over a finite extension embeds over the ground field

For a basis b of L/K use the homogeneous coordinates bⱼ Xᵢ. The graded
map need not be surjective in degree zero. It is surjective in every
positive degree, so all induced maps of affine chart rings are surjective.
-/

namespace BinomialPowerSums.ExtensionEmbedding
open AlgebraicGeometry CategoryTheory ProjectivePolynomialChart HomogeneousLocalization
open MvPolynomial SetLike
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {K L σ τ κ : Type} [Field K] [Field L] [Algebra K L] [Fintype τ]
    (b : Module.Basis τ K L) (e : κ ≃ τ × σ)

private def imageX (i : κ) : MvPolynomial σ L := C (b (e i).1) * X (e i).2

private def graded : Grading κ K →+*ᵍ Grading σ L where
  toRingHom := eval₂Hom (C.comp (algebraMap K L)) (imageX b e)
  map_mem := by
    intro n p hp
    change (p.eval₂ (C.comp (algebraMap K L)) (imageX b e)).IsHomogeneous n
    have hc (a : K) : ((C.comp (algebraMap K L)) a : MvPolynomial σ L).IsHomogeneous 0 :=
      isHomogeneous_C _ _
    have hx (i : κ) : (imageX b e i).IsHomogeneous 1 :=
      (isHomogeneous_X L _).C_mul _
    simpa only [one_mul] using (show p.IsHomogeneous n from hp).eval₂ _ _ hc hx

omit [Fintype τ] in
private theorem graded_X (i : κ) : graded b e (X i) = C (b (e i).1) * X (e i).2 :=
  eval₂Hom_X' _ _ _

omit [Fintype τ] in
private theorem graded_C (a : K) : graded b e (C a) = C (algebraMap K L a) :=
  eval₂Hom_C _ _ _

private theorem mul_X_range (p : MvPolynomial σ L) (i : σ) :
    p * X i ∈ (graded b e).toRingHom.range := by
  have hc (a : L) (j : σ) : C a * X j ∈ (graded b e).toRingHom.range := by
    refine ⟨∑ r, C (b.repr a r) * X (e.symm (r,j)), ?_⟩
    change graded b e _ = _
    simp only [map_sum, map_mul, graded_C, graded_X, e.apply_symm_apply, ← mul_assoc]
    simp only [← map_mul (C : L →+* MvPolynomial σ L)]
    rw [← Finset.sum_mul, ← map_sum]
    have he := b.sum_repr a
    simp only [Algebra.smul_def] at he
    rw [he]
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a i
  | add p q hp hq =>
    rw [add_mul]
    exact (graded b e).toRingHom.range.add_mem hp hq
  | mul_X p j hp =>
    rw [mul_right_comm]
    exact (graded b e).toRingHom.range.mul_mem hp (by simpa using hc 1 j)

private theorem positive_range {n : ℕ} (hn : 0 < n) (p : MvPolynomial σ L)
    (hp : p ∈ Grading σ L n) :
    ∃ a : MvPolynomial κ K, a ∈ Grading κ K n ∧ graded b e a = p := by
  have h (q : MvPolynomial σ L) : q - C (constantCoeff q) ∈ (graded b e).toRingHom.range := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact (graded b e).toRingHom.range.add_mem hp hq
    | mul_X p i _ =>
      simpa using mul_X_range b e p i
  have hz : constantCoeff p = 0 :=
    (show p.IsHomogeneous n from hp).coeff_eq_zero (by simpa using hn.ne)
  obtain ⟨a,ha⟩ := h p
  change graded b e a = _ at ha
  rw [hz,map_zero, sub_zero] at ha
  refine ⟨_,(DirectSum.decompose (Grading κ K) a n).property, ?_⟩
  rw [GradedRingHom.map_directSumDecompose, ha]
  exact DirectSum.decompose_of_mem_same _ hp

private theorem relevant :
    HomogeneousIdeal.irrelevant (Grading σ L) ≤
      (HomogeneousIdeal.irrelevant (Grading κ K)).map (graded b e) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn p hp
  obtain ⟨a,ha,rfl⟩ := positive_range b e hn p hp
  exact Ideal.mem_map_of_mem (graded b e).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hn ha)

def embed : projectiveSpace σ L ⟶ projectiveSpace κ K :=
  Proj.map (graded b e) (relevant b e)

private theorem away_surjective (i : κ) :
    Function.Surjective (Away.map (graded b e) (X i)) := by
  let f := graded b e
  have h := isHomogeneous_X K i
  obtain hf : f (X i) ∈ Grading σ L 1 := f.map_mem h
  intro z
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective _ hf z
  have hn : 0 < (n+1) • (1 : ℕ) := by simp
  have hp : a * f (X i) ∈ Grading σ L ((n+1) • (1 : ℕ)) := by
    rw [add_smul, one_smul]
    exact SetLike.mul_mem_graded ha hf
  obtain ⟨p,hp',he⟩ := positive_range b e hn _ hp
  use Away.mk _ (isHomogeneous_X K i) (n+1) p hp'
  rw [Away.map_mk]
  apply val_injective
  rw [Away.val_mk, Away.val_mk, he, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, pow_succ, f]
  ring

instance closed : IsClosedImmersion (embed b e) := by
  let G := Grading κ K
  let H := Grading σ L
  let f := graded b e
  let hf := relevant b e
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _
    (iSup_coordinateOpens κ K)]
  intro i
  let x : MvPolynomial κ K := X i
  have hx : x ∈ G 1 := isHomogeneous_X K i
  let a := Proj.basicOpenIsoSpec G x hx one_pos
  let c := Proj.basicOpenIsoSpec H (f x) (f.map_mem hx) one_pos
  let g := Proj.map f hf
  change IsClosedImmersion (g ∣_ Proj.basicOpen G x)
  have heq : c.inv ≫ g ∣_ Proj.basicOpen G x ≫ a.hom =
      Spec.map (CommRingCat.ofHom (Away.map f x)) := by
    apply (cancel_mono (a.inv ≫ (Proj.basicOpen G x).ι)).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]
    exact Proj.awayι_comp_map f hf one_pos x hx
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) c.inv,
    ← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ a.hom,
    Category.assoc, heq]
  exact IsClosedImmersion.spec_of_surjective _ (away_surjective b e i)

omit [Fintype τ] in
private theorem constants_map (s : MvPolynomial κ K) (a : K) :
    Away.map (graded b e) s
      (fromZeroRingHom (Grading κ K) _ (scalarEquiv κ K a)) =
    fromZeroRingHom (Grading σ L) _ (scalarEquiv σ L (algebraMap K L a)) := by
  apply val_injective
  simp only [Away.map, fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    HomogeneousLocalization.map_mk, val_mk]
  congr 1
  · exact graded_C b e a
  · exact Subtype.ext (map_one (graded b e))

theorem embed_over :
    embed b e ≫ structureMap κ K =
      structureMap σ L ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  refine (Proj.mapAffineOpenCover _ (relevant b e)).openCover.hom_ext _ _ fun s ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f, embed,
    structureMap, Category.assoc, Proj.awayι_comp_map_assoc (graded b e) _ s.1.2 _ s.2.2,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (constants_map b e _)

end
end BinomialPowerSums.ExtensionEmbedding
