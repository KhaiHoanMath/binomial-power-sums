import BinomialPowerSums.KatzTwistCoordinates
import BinomialPowerSums.RelativeKaehlerSheaf

/-!
# Structural scalars on projective charts

The constant function given by the structural map on a chart is the
degree-zero homogeneous fraction of the corresponding scalar. This
identification ensures generation holds for exactly the algebra structure
used for the relative Kähler sheaf.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ProjectivePolynomialChart MvPolynomial HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {k σ : Type} [CommRing k]

variable {Y : Scheme.{0}}

def scalar (p : Y ⟶ Spec (.of k)) (U : Y.Opens) : CommRingCat.of k ⟶ Γ(Y,U) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U le_top

theorem scalar_spec (p : Y ⟶ Spec (.of k)) (U : Y.Opens) :
    U.toSpecΓ ≫ Spec.map (scalar p U) = U.ι ≫ p := by
  change U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    p.appTop ≫ Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) = _
  rw [Spec.map_comp,Spec.map_comp,Category.assoc (Spec.map _),
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc,← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

theorem scalar_chart (i : σ) :
    scalar (structureMap σ k) (standard k i) =
    (scalarEquiv σ k).toCommRingCatIso.hom ≫
    CommRingCat.ofHom (fromZeroRingHom (Grading σ k) (Submonoid.powers (X i))) ≫
      Proj.awayToSection (Grading σ k) (X i) := by
  let e := Proj.basicOpenIsoSpec (Grading σ k) (X i) (isHomogeneous_X k i) one_pos
  have : IsAffine (standard k i).toScheme :=
    Proj.isAffineOpen_basicOpen (Grading σ k) _ (isHomogeneous_X k i) one_pos
  have : IsIso (standard k i).toSpecΓ := by unfold Scheme.Opens.toSpecΓ; infer_instance
  apply Spec.map_injective
  apply (cancel_epi (standard k i).toSpecΓ).mp
  rw [scalar_spec,Spec.map_comp,Spec.map_comp,Category.assoc (Spec.map _),← Category.assoc]
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc e.inv (standard k i).ι,← Category.assoc e.inv]
  change Proj.awayι _ _ (isHomogeneous_X k i) one_pos ≫ structureMap σ k = (e.inv ≫ e.hom) ≫ _
  rw [structureMap,Proj.awayι_toSpecZero_assoc,Iso.inv_hom_id,Category.id_comp]

def fromChart (k : Type) [CommRing k] (i : σ) :
    Coords k i →+* Γ(projectiveSpace σ k,standard k i) :=
  (Proj.awayToSection (Grading σ k) (X i)).hom.comp (chartEquiv k i).symm.toRingHom

theorem fromChart_C (i : σ) (a : k) :
    fromChart k i (C a) = scalar (structureMap σ k) (standard k i) a := by
  rw [scalar_chart]
  change (Proj.awayToSection (Grading σ k) (X i)) ((chartEquiv k i).symm (C a)) = _
  rw [← chartEquiv_constants (k := k) i a,RingEquiv.symm_apply_apply]
  rfl

theorem fromChart_X (i : σ) (j : {j : σ // j ≠ i}) :
    fromChart k i (X j) = coord k i j.val := by
  change (Proj.awayToSection (Grading σ k) (X i)) ((chartEquiv k i).symm (X j)) = _
  rw [← chart_coord i j.val j.prop,RingEquiv.symm_apply_apply]
  rfl

theorem fromChart_surjective (i : σ) : Function.Surjective (fromChart k i) := by
  let e := Proj.basicOpenIsoAway (Grading σ k) (X i) (isHomogeneous_X k i) one_pos
  intro y
  refine ⟨chartEquiv k i (e.inv y),?_⟩
  change e.hom ((chartEquiv k i).symm (chartEquiv k i (e.inv y))) = _
  rw [RingEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom e.inv_hom_id y

end
end BinomialPowerSums.KatzProjective
