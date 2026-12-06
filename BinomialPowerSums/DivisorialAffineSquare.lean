import BinomialPowerSums.DivisorialCoordinateChange
import BinomialPowerSums.RelativeKaehlerSheaf

/-! # The two rings of functions on an affine chart and an affine subchart -/
namespace BinomialPowerSums.DivisorialLog
open AlgebraicGeometry CategoryTheory SchemeForms TopologicalSpace Opposite
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K))

/-- An affine chart over K identifies its entire coordinate algebra with
the regular functions on its open image, as K-algebras. -/
def chartCoordinateEquiv (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    A ≃ₐ[K] (regularAlgebras p).obj (op (j ''ᵁ ⊤)) :=
  AlgEquiv.ofBijective (chartCoordinates p j hj)
    (((Scheme.ΓSpecIso (.of A)).symm ≪≫ (j.appIso ⊤).symm).commRingCatIsoToRingEquiv.bijective)

/-- Restriction to the open subchart corresponds, under both coordinate
equivalences, to the given homomorphism of coordinate algebras. -/
def chartSquare_of_images (a : A →ₐ[K] S) (j : Spec (.of A) ⟶ X) (j' : Spec (.of S) ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion j']
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hj' : j' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K S)))
    (hc : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j = j')
    (V T : X.Opens) (h : T≤V) (hV : V=j ''ᵁ ⊤) (hT : T=j' ''ᵁ ⊤) :
    ChartSquare a (((regularAlgebras p).map (homOfLE h).op).hom) := by
  subst V
  subst T
  exact ⟨chartCoordinateEquiv p j hj,chartCoordinateEquiv p j' hj',
    chartCoordinates_restrict p a j j' hj hj' hc (homOfLE h)⟩

end
end BinomialPowerSums.DivisorialLog
