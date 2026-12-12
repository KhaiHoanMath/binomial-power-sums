import BinomialPowerSums.DivisorialRingComplex

/-! # Change of the algebra presheaf in the ring model

Every natural map of algebra presheaves induces pullback of logarithmic
wedges. In particular the actual absolute algebra of a structure map
can be replaced by the same algebra viewed by restriction of scalars.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory TopologicalSpace Opposite UniversalExterior
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
    {R S T : (Opens X)ᵒᵖ ⥤ CommAlgCat.{u} K} (e : R ⟶ S) (U : Opens X) (b : Option ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

private theorem pull_mem (n : ℕ) (V : (Opens X)ᵒᵖ) (x : term R U b n V) :
    (formFunctor K n).map (e.app ((meetFunctor U).obj V)) x.val ∈ term S U b n V := by
  have h : (rho S U V).comp (e.app V).hom =
      (e.app ((meetFunctor U).obj V)).hom.comp (rho R U V) :=
    congrArg CommAlgCat.Hom.hom (e.naturality (restrictionArrow U V)).symm
  exact ringWeight_pullback _ _ _ _ h n (bound b n) x.2

/-- Pullback on weighted sections. -/
def pullP (n : ℕ) : presheaf R U b n ⟶ presheaf S U b n where
  app V := ModuleCat.ofHom <| (((formFunctor K n).map (e.app ((meetFunctor U).obj V))).hom.comp
    (term R U b n V).subtype).codRestrict _ (pull_mem e U b n V)
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.congr_fun ((Functor.whiskerRight e (formFunctor K n)).naturality
      ((meetFunctor U).map i)) x.1

/-- Pullback on complexes. -/
def pull : complex R U b ⟶ complex S U b :=
  CochainComplex.ofHom (pullP e U b) fun n => by
    rw [complex_d, complex_d]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (pullForm_d (e.app ((meetFunctor U).obj V)).hom n).symm x.val

theorem pull_comp (f : S ⟶ T) : pull e U b ≫ pull f U b = pull (e ≫ f) U b := by
  apply HomologicalComplex.hom_ext
  intro n
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let W := (meetFunctor U).obj V
  exact CategoryTheory.congr_fun ((formFunctor K n).map_comp (e.app W) (f.app W)).symm x.1

theorem pull_id : pull (𝟙 R) U b = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact CategoryTheory.congr_fun ((formFunctor K n).map_id (R.obj ((meetFunctor U).obj V))) x.1

/-- An isomorphism of coefficient presheaves identifies the logarithmic complexes. -/
def pullIso (a : R ≅ S) : complex R U b ≅ complex S U b where
  hom := pull a.hom U b
  inv := pull a.inv U b
  hom_inv_id := by rw [pull_comp, Iso.hom_inv_id, pull_id]
  inv_hom_id := by rw [pull_comp, Iso.inv_hom_id, pull_id]

theorem pull_increase {b c : Option ℕ} (h : Below b c) :
    pull e U b ≫ increase S U h = increase R U h ≫ pull e U c := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

theorem pullIso_increase (a : R ≅ S) {b c : Option ℕ} (h : Below b c) :
    sheafIncrease R U h ≫ ((sh K X).mapIso (pullIso U c a)).hom =
      ((sh K X).mapIso (pullIso U b a)).hom ≫ sheafIncrease S U h := by
  unfold sheafIncrease
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (sh K X).map (pull_increase a.hom U h).symm

end
end BinomialPowerSums.DivisorialLog.RingComplex
