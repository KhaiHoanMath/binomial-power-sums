import BinomialPowerSums.ClosedStratumProducts

/-! # Ambient lifts of sections on a closed stratum

Over an affine open, every section of the exterior forms on a closed
stratum is the restriction of an ambient exterior form. These restrictions
are functorial on smaller opens. -/

namespace BinomialPowerSums.ClosedForms
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite UniversalExterior
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

private theorem pullForm_surjective {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Surjective f) (q : ℕ) :
    Function.Surjective (pullForm f q) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  intro x
  have hx : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B q (M:=Ω[B⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    choose w hw using fun i => KaehlerDifferential.map_surjective_of_surjective K K A B hf (v i)
    refine ⟨exteriorPower.ιMulti A q w,?_⟩
    exact (exteriorPullback_wedge K A B w).trans (congrArg (exteriorPower.ιMulti B q) (funext hw))
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hf c
    exact ⟨b • a,(map_smul (exteriorPullback K A B q) b a).trans
      (IsScalarTower.algebraMap_smul B b _).symm⟩

variable (p : X ⟶ Spec (.of K)) (I : X.IdealSheafData)

/-- Pull an ambient ring form back to the actual closed subscheme, and
then take the canonical section of its sheaf of exterior forms. -/
def fromAmbient (V : X.Opens) (q : ℕ) :
    (⋀[ambient p V]^q Ω[ambient p V⁄K]) →ₗ[K] sections p I V q :=
  (unit p I V q).hom.comp (pullForm (toStratum p I V) q)

theorem fromAmbient_surjective {V : X.Opens} (h : IsAffineOpen V) (q : ℕ) :
    Function.Surjective (fromAmbient p I V q) := by
  have : IsIso (unit p I V q) := isIso_toSheafify_exterior_affine _ (h.preimage I.subschemeι) q
  exact (ConcreteCategory.bijective_of_isIso (unit p I V q)).2.comp
    (pullForm_surjective (toStratum p I V) (I.subschemeι_app_surjective ⟨V,h⟩) q)

set_option maxHeartbeats 900000 in
private theorem compose_pull {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C] (f : A →ₐ[K] B) (g : B →ₐ[K] C)
    (q : ℕ) (x : ⋀[A]^q Ω[A⁄K]) :
    pullForm g q (pullForm f q x) = pullForm (g.comp f) q x :=
  ConcreteCategory.congr_hom ((formFunctor K q).map_comp (CommAlgCat.ofHom f)
    (CommAlgCat.ofHom g)).symm x

theorem fromAmbient_restrict {V W : X.Opens} (a : W ⟶ V) (q : ℕ) (x : ⋀[ambient p V]^q Ω[ambient p V⁄K]) :
    restrict p I a q (fromAmbient p I V q x) =
      fromAmbient p I W q (pullForm (ambientMap p a) q x) := by
  refine (ConcreteCategory.congr_hom (unit_naturality p I a q) (pullForm (toStratum p I V) q x)).trans ?_
  apply congrArg (unit p I W q)
  change pullForm (stratumMap p I a) q (pullForm (toStratum p I V) q x) =
    pullForm (toStratum p I W) q (pullForm (ambientMap p a) q x)
  rw [compose_pull,compose_pull,toStratum_naturality]

end
end BinomialPowerSums.ClosedForms
