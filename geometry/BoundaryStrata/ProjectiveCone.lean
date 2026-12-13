import BoundaryStrata.ProjectiveSpaceBundle
import Hironaka.Scheme.BlowUp.CoordinateSubspace.ExceptionalProj
import Hironaka.Scheme.BlowUpSequence.Pushforward
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.ProductCenter

/-! # Projectivity of blowup sequences over a projective scheme

Finite projective space is the exceptional divisor of the blowup of affine
space at the origin. We embed a projective scheme into this exceptional
divisor and push its entire blowup sequence into the affine ambient sequence.
The resulting ambient sequence is projective over affine space. Restriction
to the origin then gives an actual finite projective-space embedding over the
original field. This construction does not assume a general composition
theorem for projective morphisms.
-/

namespace BinomialPowerSums.ProjectiveCone

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Scheme.Hom
open MvPolynomial ProjectivePolynomialChart CoordinateSubspace
open Scheme.IdealSheafData ProjectiveEmbedding
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {R S σ τ : Type} [CommRing R] [CommRing S]

private def renameGraded (e : σ ≃ τ) : Grading σ R →+*ᵍ Grading τ R where
  toRingHom := (MvPolynomial.renameEquiv R e).toRingHom
  map_mem hp := hp.rename_isHomogeneous

private theorem rename_relevant (e : σ ≃ τ) :
    HomogeneousIdeal.irrelevant (Grading τ R) ≤
      (HomogeneousIdeal.irrelevant (Grading σ R)).map (renameGraded (R := R) e) := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
  refine (Proj.irrelevant_le_span_range_X τ R).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  have he : renameGraded (R := R) e (X (e.symm j)) = X j := by
    simp [renameGraded, MvPolynomial.renameEquiv_apply]
  rw [← he]
  exact Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (isHomogeneous_X R _))

/-- Reindexing homogeneous coordinates, retained as an actual closed immersion. -/
def reindex (e : σ ≃ τ) : projectiveSpace τ R ⟶ projectiveSpace σ R :=
  Proj.map (renameGraded e) (rename_relevant e)

instance (e : σ ≃ τ) : IsClosedImmersion (reindex (R := R) e) := by
  apply Proj.isClosedImmersion_map_of_surjective
  exact (MvPolynomial.renameEquiv R e).surjective

@[reassoc]
theorem reindex_over (e : σ ≃ τ) :
    reindex (R := R) e ≫ structureMap σ R = structureMap τ R := by
  rw [reindex, structureMap, structureMap, Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  change MvPolynomial.rename e (C r) = C r
  exact MvPolynomial.rename_C e r

/-- Projectivity descends from an affine ambient base to a closed affine
subscheme through which the given morphism already factors. -/
theorem projective_of_closed_affine_postcomp {Y : Scheme}
    (f : R →+* S) (hf : Function.Surjective f) (p : Y ⟶ Spec (.of S))
    [IsProjective (p ≫ Spec.map (CommRingCat.ofHom f))] : IsProjective p := by
  let : Algebra R S := f.toAlgebra
  obtain ⟨n,i,hi,hover⟩ := projective_affine_embedding
    (p ≫ Spec.map (CommRingCat.ofHom f))
  let H := Proj.isPullback_projMap (Option (Fin n)) R S
  have hw : p ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      i ≫ Proj.projToSpec (Option (Fin n)) R := hover.symm
  let j := H.lift p i hw
  have hj : j ≫ Proj.projMap (Option (Fin n)) R S = i := H.lift_snd p i hw
  have : IsClosedImmersion (Proj.projMap (Option (Fin n)) R S) := by
    apply Proj.isClosedImmersion_map_of_surjective
    exact MvPolynomial.map_surjective _ hf
  have : IsClosedImmersion (j ≫ Proj.projMap (Option (Fin n)) R S) := by
    rw [hj]
    exact hi
  have : IsClosedImmersion j :=
    IsClosedImmersion.of_comp_isClosedImmersion j (Proj.projMap (Option (Fin n)) R S)
  exact projective_of_embedding p n j (H.lift_fst p i hw)

/-- The final closed immersion produced by pushing a blowup sequence
along a closed immersion of its original base. -/
def pushforwardLastHom {Y : Scheme} (B : BlowUpSequence Y) :
    {X : Scheme} → (j : Y ⟶ X) → [IsClosedImmersion j] →
      (B.last ⟶ (B.pushforward j).last) := by
  refine BlowUpSequence.rec
    (motive := fun Y B => {X : Scheme} → (j : Y ⟶ X) → [IsClosedImmersion j] →
      (B.last ⟶ (B.pushforward j).last)) ?_ ?_ B
  · intro Y X j hj
    exact j
  · intro Y D tail ih X j hj
    exact ih (pushforwardBlowUp j D)

theorem pushforwardLastHom_closed {Y : Scheme} (B : BlowUpSequence Y)
    {X : Scheme} (j : Y ⟶ X) [IsClosedImmersion j] :
      IsClosedImmersion (pushforwardLastHom B j) := by
  induction B generalizing X with
  | nil Y => exact inferInstanceAs (IsClosedImmersion j)
  | cons Y D tail ih => exact ih (pushforwardBlowUp j D)

@[reassoc]
theorem pushforwardLastHom_over {Y : Scheme} (B : BlowUpSequence Y)
    {X : Scheme} (j : Y ⟶ X) [IsClosedImmersion j] :
      pushforwardLastHom B j ≫ (B.pushforward j).composite = B.composite ≫ j := by
  induction B generalizing X with
  | nil Y =>
    change j ≫ 𝟙 _ = 𝟙 _ ≫ j
    rw [Category.comp_id, Category.id_comp]
  | cons Y D tail ih =>
    change pushforwardLastHom tail (pushforwardBlowUp j D) ≫
      (tail.pushforward (pushforwardBlowUp j D)).composite ≫ (D.map j).blowUpπ =
      (tail.composite ≫ D.blowUpπ) ≫ j
    rw [← Category.assoc, ih (pushforwardBlowUp j D), Category.assoc,
      pushforwardBlowUp_π, Category.assoc]

/-- The affine Rees construction and the global ideal-sheaf construction
are isomorphic over their original affine base. -/
theorem affine_global_blowup_iso (I : Ideal R) :
    ∃ e : affineBlowUp I ≅ (specIdealSheaf I).blowUp,
      e.hom ≫ (specIdealSheaf I).blowUpπ = affineBlowUp.π I := by
  have h : IsBlowUp (specIdealSheaf I) (affineBlowUp.π I) := {
    admissible := affineBlowUp.isInvertible_exceptionalIdeal I
    existsUnique_lift := fun f hf => affineBlowUp.existsUnique_lift I f hf }
  obtain ⟨e,he,_⟩ := h.exists_iso (blowUp.isBlowUp (specIdealSheaf I))
  exact ⟨e,he⟩

/-- The coordinate origin has exactly the original coefficient ring. -/
def originQuotientEquiv (R : Type) [CommRing R] (n : ℕ) :
    (MvPolynomial (Fin n) R ⧸ centerIdeal R n n) ≃ₐ[R] R := by
  have : IsEmpty {i : Fin n // ¬ i.val < n} := ⟨fun i => i.2 i.1.2⟩
  exact (quotientCenterAlgEquiv R n n).trans (MvPolynomial.isEmptyAlgEquiv R _)

/-- The quotient map defining the origin, over the original coefficient ring. -/
def originAugmentation (R : Type) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R →+* R :=
  (originQuotientEquiv R n).toRingHom.comp (Ideal.Quotient.mk (centerIdeal R n n))

theorem originAugmentation_surjective (R : Type) [CommRing R] (n : ℕ) :
    Function.Surjective (originAugmentation R n) :=
  (originQuotientEquiv R n).surjective.comp Ideal.Quotient.mk_surjective

/-- Finite projective space embeds as the exceptional divisor of the
blowup of affine space at its coordinate origin, over that same origin. -/
theorem projective_origin_embedding (R : Type) [CommRing R] (n : ℕ) :
    ∃ i : projectiveSpace (Option (Fin n)) R ⟶
        (specIdealSheaf (centerIdeal R (n+1) (n+1))).blowUp,
      IsClosedImmersion i ∧
        i ≫ (specIdealSheaf (centerIdeal R (n+1) (n+1))).blowUpπ =
          structureMap (Option (Fin n)) R ≫
            Spec.map (CommRingCat.ofHom (originAugmentation R (n+1))) := by
  let A := MvPolynomial (Fin (n+1)) R
  let I := centerIdeal R (n+1) (n+1)
  let Q := A ⧸ I
  let : Algebra Q R := (originQuotientEquiv R (n+1)).toRingHom.toAlgebra
  let d := Proj.projMap (Fin (n+1)) Q R
  have : IsClosedImmersion d := by
    apply Proj.isClosedImmersion_map_of_surjective
    exact MvPolynomial.map_surjective _ (originQuotientEquiv R (n+1)).surjective
  obtain ⟨e,he⟩ := affine_global_blowup_iso I
  let a := reindex (R := R) (_root_.finSuccEquiv n)
  have ha : a ≫ Proj.projToSpec (Fin (n+1)) R =
      structureMap (Option (Fin n)) R := by
    exact reindex_over (R := R) (_root_.finSuccEquiv n)
  let b := projInitial R (n+1) (n+1) le_rfl
  have hb : b ≫ affineBlowUp.π I =
      Proj.projToSpec (Fin (n+1)) Q ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
    exact projInitial_π R (n+1) (n+1) le_rfl
  refine ⟨a ≫ d ≫ b ≫ e.hom,inferInstance,?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, he, hb]
  rw [← Category.assoc d, Proj.projMap_projToSpec, Category.assoc,
    ← Category.assoc a, ha, ← Spec.map_comp]
  rfl

/-- Every finite blowup sequence on a scheme projective over a field
has an absolutely projective structural map over that original field. -/
theorem projective_blowup_sequence (k : Type) [Field k] {Y : Scheme}
    (p : Y ⟶ Spec (.of k)) [IsProjective p] (B : BlowUpSequence Y) :
    IsProjective (B.composite ≫ p) := by
  obtain ⟨n,a,ha,hap⟩ := projective_affine_embedding p
  obtain ⟨b,hb,hbπ⟩ := projective_origin_embedding k n
  let R := MvPolynomial (Fin (n+1)) k
  let D := specIdealSheaf (centerIdeal k (n+1) (n+1))
  let j := a ≫ b
  have : IsClosedImmersion j := inferInstance
  let T := B.pushforward j
  let C := BlowUpSequence.cons (Spec (.of R)) D T
  have hC : IsProjective C.composite := C.isProjective_composite
  have hi : IsClosedImmersion (pushforwardLastHom B j) := pushforwardLastHom_closed B j
  have he : pushforwardLastHom B j ≫ C.composite =
      (B.composite ≫ p) ≫ Spec.map (CommRingCat.ofHom (originAugmentation k (n+1))) := by
    change pushforwardLastHom B j ≫ (B.pushforward j).composite ≫ D.blowUpπ = _
    rw [← Category.assoc, pushforwardLastHom_over, Category.assoc]
    dsimp only [j]
    rw [Category.assoc, hbπ, ← Category.assoc a, hap, Category.assoc]
  have hproj : IsProjective ((B.composite ≫ p) ≫
      Spec.map (CommRingCat.ofHom (originAugmentation k (n+1)))) := by
    rw [← he]
    exact projective_closed_comp (pushforwardLastHom B j) C.composite
  exact projective_of_closed_affine_postcomp (originAugmentation k (n+1))
    (originAugmentation_surjective k (n+1)) (B.composite ≫ p)

end
end BinomialPowerSums.ProjectiveCone
