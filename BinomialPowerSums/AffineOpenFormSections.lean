import BinomialPowerSums.DeRhamOpenRestriction
import BinomialPowerSums.AffineComplementExterior
import Mathlib.AlgebraicGeometry.AffineScheme

/-! # The de Rham sheafification unit on every affine open

Both the ring and its K-algebra structure come from the given morphism
to Spec K. On an affine open, in any ambient scheme, the units in all
exterior degrees are isomorphisms.
-/
namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem transferUnit {X : TopCat.{u}} {P Q : X.Presheaf (ModuleCat.{u} K)}
    (e : P ≅ Q) (V : (Opens X)ᵒᵖ)
    (hQ : IsIso ((toSheafify (Opens.grothendieckTopology X) Q).app V)) :
    IsIso ((toSheafify (Opens.grothendieckTopology X) P).app V) := by
  let J := Opens.grothendieckTopology X
  let s := ((sheafToPresheaf _ _).mapIso ((presheafToSheaf J _).mapIso e)).app V
  have h := NatTrans.congr_app (toSheafify_naturality J e.hom) V
  change e.hom.app V ≫ (toSheafify J Q).app V = (toSheafify J P).app V ≫ s.hom at h
  apply (isIso_comp_right_iff _ s.hom).mp
  rw [← h]
  infer_instance

private theorem unit_on_image {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (p : Y ⟶ Spec (.of K)) (U : X.Opens) (n : ℕ)
    (h : IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
      (formPresheaf (SchemeForms.regularAlgebras (f ≫ p)) n)).app (op U))) :
    IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
      (formPresheaf (SchemeForms.regularAlgebras p) n)).app (op (f ''ᵁ U))) := by
  let F := formPresheaf (SchemeForms.regularAlgebras p) n
  let G := f.opensFunctor
  let J := Opens.grothendieckTopology (TopCat.of X)
  let L := Opens.grothendieckTopology (TopCat.of Y)
  let e : G.op ⋙ F ≅ formPresheaf (SchemeForms.regularAlgebras (f ≫ p)) n :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (openAlgebrasIso f p) (formFunctor K n)
  have hi := transferUnit e (op U) h
  let j := (G.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} K) J L).app F
  let b := ((sheafToPresheaf _ _).mapIso j).app (op U)
  have he := NatTrans.congr_app (G.toSheafify_pullbackSheafificationCompatibility (ModuleCat.{u} K) J L F) (op U)
  change (toSheafify J (G.op ⋙ F)).app (op U) ≫ b.hom = (toSheafify L F).app (op (f ''ᵁ U)) at he
  rw [← he]
  infer_instance

theorem isIso_exteriorUnit_affineOpen {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) (n : ℕ) :
    IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
      (formPresheaf (SchemeForms.regularAlgebras p) n)).app (op U)) := by
  let i := hU.fromSpec
  have htop : i ''ᵁ ⊤ = U := i.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  rw [← htop]
  apply unit_on_image i p ⊤ n
  obtain ⟨g,hg⟩ := Spec.map_surjective (i ≫ p)
  rw [← hg]
  let : Algebra K Γ(X, U) := g.hom.toAlgebra
  have h := DivisorialLog.isIso_regular_basic (K := K) (1 : Γ(X,U)) n
  change IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of (Spec Γ(X, U))))
    (formPresheaf (SchemeForms.regularAlgebras (Spec.map g)) n)).app (op (PrimeSpectrum.basicOpen (1 : Γ(X, U))))) at h
  rwa [PrimeSpectrum.basicOpen_one] at h

/-- On every affine open, sections of the true relative de Rham sheaf are
the ordinary exterior Kähler power of the ring of sections. -/
def affineOpenExteriorIso {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) (n : ℕ) :
    ((sheafDeRhamComplex p).X n).obj.obj (op U) ≅
      (formPresheaf (SchemeForms.regularAlgebras p) n).obj (op U) := by
  haveI := isIso_exteriorUnit_affineOpen p U hU n
  exact (asIso ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
    (formPresheaf (SchemeForms.regularAlgebras p) n)).app (op U))).symm

end
end BinomialPowerSums.UniversalExterior
