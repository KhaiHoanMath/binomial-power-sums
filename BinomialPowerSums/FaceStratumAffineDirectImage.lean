import BinomialPowerSums.AffineDirectImageCharts
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Derived direct images of the actual regular de Rham complex of a face

A face has a global coframe. On any affine open subchart its coefficient
sections pull back by the canonical isomorphisms of structure rings.
The principal-cover Čech calculation therefore applies to every affine
inverse image of an affine open on the target.
-/

namespace BinomialPowerSums.AffineDirectImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open AffineRegular AffineCech AffineCechLifting RelativeTopDeRham
noncomputable section
universe u
variable {K A S : Type u} [Field K] [CommRing A] [Algebra K A] [CommRing S]
set_option backward.isDefEq.respectTransparency false

variable (k : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion k]
private abbrev T (d q : ℕ) := (k.isOpenEmbedding.sheafPullback (ModuleCat K)).obj (freeFormSheaf K A d q)

private def coords {ι : Type u} (f : ι → S) {d q n : ℕ} (a : Row (T (K := K) k d q) f n)
    (w : Fin q ↪o Fin d) : SectionCochain f n := fun s => (k.appIso (chart f s)).hom ((a s).1 w)

private theorem coords_d {ι : Type u} (f : ι → S) {d q n : ℕ} (a : Row (T (K := K) k d q) f n)
    (w : Fin q ↪o Fin d) (s : Fin (n+1) → ι) :
    coords k f (differential (T (K := K) k d q) f a) w s = sectionD f (coords k f a w) s := by
  rw [sectionD_zsmul]
  change (k.appIso (chart f s)).hom (((∑ i : Fin (n+1), (-1 : ℤ)^i.val • _) :
    sectionModule K (Fin.elim0 : Fin 0 → Fin d) (Fin.elim0 : Fin 0 → A) q (k ''ᵁ chart f s)).1 w) = _
  rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (k.appIso (chart f s)).hom ((-1 : ℤ)^i.val • _) = (-1 : ℤ)^i.val • _
  rw [map_zsmul]
  apply congrArg ((-1 : ℤ)^i.val • ·)
  exact CategoryTheory.congr_fun (k.appIso_hom_naturality (homOfLE (chart_le_delete f s i)).op) ((a (i.removeNth s)).1 w)

/-- Restricting a globally free sheaf of form coefficients to any affine
open subchart preserves exactness on every finite principal cover. -/
theorem free_acyclicOnChart (d q : ℕ) :
    AcyclicOnChart k.base k.isOpenEmbedding (freeFormSheaf K A d q) := by
  intro b ι _ f cover n a ha
  have hc (w : Fin q ↪o Fin d) : sectionD f (coords k f a w) = 0 := by
    funext s
    rw [← coords_d,ha]
    exact map_zero _
  choose v hv using fun w => principal_section_cocycle_is_boundary b f n cover (coords k f a w) (hc w)
  let z : Row (T (K := K) k d q) f (n+1) := fun s =>
    ⟨fun w => (k.appIso (chart f s)).inv (v w s), fun _ _ j => j.elim0⟩
  have hz (w : Fin q ↪o Fin d) : coords k f z w = v w := by
    funext s
    exact CategoryTheory.congr_fun (k.appIso (chart f s)).inv_hom_id (v w s)
  refine ⟨z,funext fun s => Subtype.ext (funext fun w => ?_)⟩
  apply (ConcreteCategory.bijective_of_isIso (k.appIso (chart f s)).hom).injective
  exact (coords_d k f z w s).trans ((congrFun (congrArg (sectionD f) (hz w)) s).trans (congrFun (hv w) s))

attribute [local instance] HasDerivedCategory.standard
open FaceStratumDeRham

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
variable {Y : Scheme.{u}} (j : Spec (CommRingCat.of (FaceRing B E)) ⟶ Y) [IsAffineHom j]

/-- For every affine morphism from the actual face to a scheme,
the ordinary direct image of its regular Kähler de Rham complex computes
the derived direct image. In particular this applies to an affine open
immersion into a compactification. -/
theorem isIso_stratum_directImage :
    IsIso (comparison j.base (stratumSheafComplex B E)) := by
  let R (i : Y.affineOpens) := Γ(Spec (CommRingCat.of (FaceRing B E)), j ⁻¹ᵁ i.1)
  let k (i : Y.affineOpens) := (i.2.preimage j).fromSpec
  refine isIso_comparison_of_affine_charts j.base Y.affineOpens Y.isBasis_affineOpens
    (fun i => R i) (fun i => (k i).base) (fun i => (k i).isOpenEmbedding) ?_ (stratumSheafComplex B E) ?_
  · intro i
    change (k i) ''ᵁ ⊤ = j ⁻¹ᵁ i.1
    exact ((k i).image_top_eq_opensRange).trans (i.2.preimage j).opensRange_fromSpec
  · intro i q
    exact free_acyclicOnChart (K := K) (k i) (frameDimension (t := t) E) q

omit [IsAffineHom j] in
/-- An affine source over an affine base maps affinely to any scheme
separated over that base. This supplies the direct-image comparison
for each of the face immersions into its proper compactification. -/
theorem isIso_stratum_directImage_over_affine {Z : Scheme.{u}} [IsAffine Z]
    (p : Y ⟶ Z) [IsSeparated p] : IsIso (comparison j.base (stratumSheafComplex B E)) := by
  let : IsAffineHom j := IsAffineHom.of_comp j p
  exact isIso_stratum_directImage B E j

end
end BinomialPowerSums.AffineDirectImage
