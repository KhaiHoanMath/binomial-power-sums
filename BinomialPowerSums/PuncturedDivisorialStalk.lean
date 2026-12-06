import BinomialPowerSums.DeRhamOpenRestriction
import BinomialPowerSums.AffinePunctureStalk
import BinomialPowerSums.DivisorialLogSheaf

/-! # The ambient stalk of the intrinsic logarithmic complex

For a principal complement D(t) in Spec A, the target of the intrinsic
logarithmic inclusion has stalk Ωⁿ over Aₓ[1/t], including at a prime of
the boundary. -/
namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior KaehlerDifferential
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {Y X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (f : Y ⟶ X) [IsOpenImmersion f]

private abbrev intersection := Opens.map f.opensRange.inclusion' ⋙ f.opensRange.isOpenEmbedding.functor
private def opensIso : intersection f ≅ Opens.map f.base ⋙ f.opensFunctor :=
  NatIso.ofComponents (fun V ↦ eqToIso (by
    change f.opensRange.isOpenEmbedding.functor.obj ((Opens.map f.opensRange.inclusion').obj V) = f ''ᵁ (f ⁻¹ᵁ V)
    rw [Opens.functor_map_eq_inf, f.image_preimage_eq_opensRange_inf, inf_comm])) (by intros; apply Subsingleton.elim)

/-- The presheaf on the open complement used by the global logarithmic
construction is the actual direct image of intrinsic de Rham forms there. -/
def onComplementOpenIso (n : ℕ) :
    onComplement p f.opensRange n ≅ ((TopCat.Sheaf.pushforward (ModuleCat.{u} K) f.base).obj
      ((sheafDeRhamComplex (f ≫ p)).X n)).obj :=
  Functor.isoWhiskerRight (NatIso.op (opensIso f).symm) (formSheaf (SchemeForms.regularAlgebras p) n).obj ≪≫
    Functor.associator _ _ _ ≪≫
      (TopCat.Presheaf.pushforward (ModuleCat.{u} K) f.base).mapIso
        ((sheafToPresheaf _ _).mapIso (openFormSheafIso f p n))

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra A B]
  [Algebra K B] [IsScalarTower K A B]
private abbrev structural := Spec.map (CommRingCat.ofHom (algebraMap K A))
private abbrev localizedMap := Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- On any affine scheme and for any model of A[1/t], the ambient stalk at
x is the exterior Kähler power of its localization away from x. -/
def ambientStalkIso (t : A) [IsLocalization.Away t B] (x : PrimeSpectrum A)
    (S : Type u) [CommRing S] [Algebra B S] [Algebra A S] [Algebra K S]
    [IsScalarTower A B S] [IsScalarTower K B S] [IsScalarTower K A S]
    [IsLocalization (Algebra.algebraMapSubmonoid B x.asIdeal.primeCompl) S] (n : ℕ) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) (onComplement (structural (K := K) (A := A)) (PrimeSpectrum.basicOpen t) n) x ≅
      ModuleCat.of K (⋀[S]^n Ω[S⁄K]) := by
  let f := localizedMap (A := A) (B := B)
  let p := structural (K := K) (A := A)
  letI : IsOpenImmersion f := IsOpenImmersion.of_isLocalization t
  have h : f.opensRange = PrimeSpectrum.basicOpen t := Opens.ext (PrimeSpectrum.localization_away_comap_range B t)
  have hp : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K A B).symm)
  let G := TopCat.Sheaf.pushforward (ModuleCat.{u} K) f.base
  let e : onComplement p f.opensRange n ≅ (G.obj ((sheafDeRhamComplex
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))).X n)).obj :=
    (onComplementOpenIso p f n) ≪≫ eqToIso (by rw [hp])
  rw [← h]
  exact (TopCat.Presheaf.stalkFunctor (X := PrimeSpectrum.Top A) (ModuleCat.{u} K) x).mapIso e ≪≫
    affineImageExteriorStalkIso (K := K) (B := B) x S n

end
end BinomialPowerSums.DivisorialLog
