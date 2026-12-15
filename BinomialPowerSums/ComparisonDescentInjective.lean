import BinomialPowerSums.AffineDirectImageCharts
import BinomialPowerSums.StratumStalkComparison

/-!
# Restriction of an injective vector sheaf to an open

A family of discontinuous sections is injective since a map into it
can be extended one stalk at a time. Restricting a split embedding
into such a family therefore still has injective source.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AffineCechLifting TopCat
noncomputable section
universe u
variable {X Y : TopCat.{u}} {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (T : X → ModuleCat.{u} K)

private def valueCocone (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ (discontinuousSheaf T).presheaf) where
  pt := T x
  ι := { app := fun U => ModuleCat.ofHom {
           toFun := fun v => v ⟨x,U.unop.2⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }
         naturality := fun _ _ _ => rfl }

private def evalAtStalk (x : X) : (discontinuousSheaf T).presheaf.stalk x ⟶ T x :=
  colimit.desc _ (valueCocone T x)

private theorem eval_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (v : (discontinuousSheaf T).presheaf.obj (op U)) :
    evalAtStalk T x ((discontinuousSheaf T).presheaf.germ U x hx v) = v ⟨x,hx⟩ :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (valueCocone T x) (op (⟨U,hx⟩ : OpenNhds x))) v

theorem discontinuous_injective : Injective (discontinuousSheaf T) := by
  constructor
  intro A B g f hf
  let st := fun x : X => Presheaf.stalkFunctor (ModuleCat.{u} K) x
  have h (x : X) : ∃ l : B.presheaf.stalk x ⟶ T x,
      (st x).map f.hom ≫ l = (st x).map g.hom ≫ evalAtStalk T x := by
    have hm : Mono ((st x).map f.hom) := Functor.map_mono (StratumStalk.stalk x) f
    obtain ⟨v,hv⟩ := ((st x).map f.hom).hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp hm))
    have he : (st x).map f.hom ≫ ModuleCat.ofHom v = 𝟙 _ := ModuleCat.hom_ext hv
    exact ⟨ModuleCat.ofHom v ≫ (st x).map g.hom ≫ evalAtStalk T x,by
      rw [← Category.assoc,he,Category.id_comp]⟩
  choose l hl using h
  let w : B ⟶ discontinuousSheaf T :=
    ⟨{ app := fun U => ModuleCat.ofHom (LinearMap.pi fun x : U.unop =>
        (l x).hom.comp (B.presheaf.germ U.unop x.1 x.2).hom)
       naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        funext x
        exact congrArg (l x) (B.presheaf.germ_res_apply' i x.1 x.2 s) }⟩
  refine ⟨w,?_⟩
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  funext x
  have he := ConcreteCategory.congr_hom (hl x) (A.presheaf.germ U.unop x.1 x.2 s)
  simp only [ModuleCat.comp_apply,st,Presheaf.stalkFunctor_map_germ_apply] at he
  exact he.trans (eval_germ T x.1 U.unop x.2 (g.hom.app _ s))

theorem pull_injective (j : Y ⟶ X) (hj : Topology.IsOpenEmbedding j)
    (A : X.Sheaf (ModuleCat.{u} K)) [Injective A] :
    Injective ((hj.sheafPullback (ModuleCat.{u} K)).obj A) := by
  let i := germEmbedding A
  have : Mono i := germEmbedding_mono A
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 A) i
  let e : Retract A (discontinuousSheaf (fun x => A.presheaf.stalk x)) := ⟨i,r,hr⟩
  have hi := Injective.of_iso
    (AffineDirectImage.restrictDiscontinuous j hj (fun x => A.presheaf.stalk x)).symm
    (discontinuous_injective _)
  exact (e.map (hj.sheafPullback (ModuleCat.{u} K))).injective

end
end BinomialPowerSums.AffineComparison
