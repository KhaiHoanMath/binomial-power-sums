import BinomialPowerSums.RelativeKaehlerSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The affine algebras of a closed stratum

On an affine open V, the quotient by the local equations of a closed
subscheme is the algebra of sections on its inverse image. We work over
the field of the structure morphism and identify the restriction maps by
their effect on the images of ambient functions.
-/

namespace BinomialPowerSums.ClosedForms
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) (I : X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false

abbrev ambient (V : X.Opens) := (SchemeForms.regularAlgebras p).obj (op V)
abbrev stratum (V : X.Opens) :=
  (SchemeForms.regularAlgebras (I.subschemeι ≫ p)).obj (op (I.subschemeι ⁻¹ᵁ V))

/-- Restriction of ambient functions to the scheme-theoretic stratum. -/
def toStratum (V : X.Opens) : ambient p V →ₐ[K] stratum p I V := by
  let i := I.subschemeι
  refine { (i.app V).hom with commutes' := fun r => ?_ }
  let b := (Scheme.ΓSpecIso (.of K)).inv
  let m := (homOfLE (show V ≤ ⊤ from le_top)).op
  have e : ((b ≫ p.appTop) ≫ X.presheaf.map m) ≫ i.app V =
      (b ≫ (i ≫ p).appTop) ≫ I.subscheme.presheaf.map ((Opens.map i.base).map m.unop).op := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, i.naturality]
    simp only [Category.assoc]
  exact congrArg (fun g : CommRingCat.of K ⟶ _ => g.hom r) e

abbrev ambientMap {V W : X.Opens} (a : W ⟶ V) :=
  ((SchemeForms.regularAlgebras p).map a.op).hom
abbrev stratumMap {V W : X.Opens} (a : W ⟶ V) :=
  ((SchemeForms.regularAlgebras (I.subschemeι ≫ p)).map
    ((Opens.map I.subschemeι.base).map a).op).hom

theorem toStratum_naturality {V W : X.Opens} (a : W ⟶ V) :
    (stratumMap p I a).comp (toStratum p I V) =
      (toStratum p I W).comp (ambientMap p a) := by
  apply AlgHom.ext
  intro x
  exact congrArg (fun g : Γ(X,V) ⟶ _ => g.hom x) (I.subschemeι.naturality a.op).symm

variable (V : X.affineOpens) {L : Ideal (ambient p V.1)} (h : I.ideal V = L)

/-- The K-algebra of the affine stratum. The ideal can be supplied in
the form of any chosen local presentation by equations. -/
def quotientEquiv : (ambient p V.1 ⧸ L) ≃ₐ[K] stratum p I V.1 :=
  (Ideal.quotientEquivAlgOfEq K (show L = RingHom.ker (toStratum p I V.1) from
    h.symm.trans (I.ker_subschemeι_app V).symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := toStratum p I V.1)
        (I.subschemeι_app_surjective V))

@[simp] theorem quotientEquiv_mk (x : ambient p V.1) :
    quotientEquiv p I V h (Ideal.Quotient.mk L x) = toStratum p I V.1 x := by
  rw [quotientEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_mk]

variable (W : X.affineOpens) {M : Ideal (ambient p W.1)} (g : I.ideal W = M)
variable (a : W.1 ⟶ V.1)

/-- Restriction between the coordinate algebras of a closed subscheme
on two nested affine charts. -/
def quotientMap : (ambient p V.1 ⧸ L) →ₐ[K] (ambient p W.1 ⧸ M) :=
  (quotientEquiv p I W g).symm.toAlgHom.comp
    ((stratumMap p I a).comp (quotientEquiv p I V h).toAlgHom)

theorem quotientEquiv_naturality :
    (stratumMap p I a).comp (quotientEquiv p I V h).toAlgHom =
      (quotientEquiv p I W g).toAlgHom.comp (quotientMap p I V h W g a) := by
  apply AlgHom.ext
  intro x
  exact ((quotientEquiv p I W g).apply_symm_apply _).symm

@[simp] theorem quotientMap_mk (x : ambient p V.1) :
    quotientMap p I V h W g a (Ideal.Quotient.mk L x) =
      Ideal.Quotient.mk M (ambientMap p a x) := by
  apply (quotientEquiv p I W g).injective
  have e := DFunLike.congr_fun (quotientEquiv_naturality p I V h W g a)
    (Ideal.Quotient.mk L x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, quotientEquiv_mk] at e
  rw [← e, quotientEquiv_mk]
  exact DFunLike.congr_fun (toStratum_naturality p I a) x

end
end BinomialPowerSums.ClosedForms
