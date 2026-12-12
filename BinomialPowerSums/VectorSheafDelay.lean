import BinomialPowerSums.HypercohomologyDelayNaturality
import BinomialPowerSums.IteratedDegreeDelayFunctor
import BinomialPowerSums.VectorSheafLinear

/-! # Changing degrees through the restricted scalar complex

Construct the degree correction over K by using the correction over k,
with the scalar comparison on both sides. Naturality for multiplication
by each element of K proves linearity. This choice of isomorphism
allows shifts of the absolute–relative sequence to be computed over k.
-/

namespace BinomialPowerSums.VectorSheafScalars
noncomputable section
open CategoryTheory DivisorialLog AffineDirectImage UniversalExterior
open BasisSheafification HypercohomologyExact DerivedOpenDirectImage
universe u
variable (k K : Type u) [Field k] [Field K] [Algebra k K] (T : TopCat.{u})
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

private abbrev L := restrictVectorSheaves.{u,u} k K T
private abbrev R := (L k K T).mapHomologicalComplex (.up ℕ)
private abbrev res := ModuleCat.restrictScalars.{u} (algebraMap k K)

variable (A : CochainComplex (Sh K T) ℕ) (w : ℕ) (q r : ℤ) (hr : (w:ℤ) + r = q)

private abbrev cmp := mapIteratedDelayIso (L k K T) (A:=A) (Iso.refl _) w

/-- The degree correction on the underlying vector spaces over k. -/
def restrictedDelayGroupIso :
    (res k K).obj (hypercohomology (iteratedDelay A w) q) ≅
      (res k K).obj (hypercohomology A r) :=
  restrictHyperIso k K T q (iteratedDelay A w) ≪≫
    (hyperFunctor k T q).mapIso (cmp k K T A w) ≪≫
    delayGroupIso (sections k T) ((R k K T).obj A) w q r hr ≪≫
    (restrictHyperIso k K T r A).symm

variable {A} {B : CochainComplex (Sh K T) ℕ}

private theorem cmp_naturality (f : A ⟶ B) :
    (R k K T).map (iteratedDelayMap f w) ≫ (cmp k K T B w).hom =
      (cmp k K T A w).hom ≫ iteratedDelayMap ((R k K T).map f) w := by
  apply iteratedDelay_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    iteratedDelayMap_f, ← Category.assoc, cmp, mapIteratedDelayIso_f, cmp, mapIteratedDelayIso_f]
  change (L k K T).map _ ≫ (L k K T).map _ ≫ 𝟙 _ = ((L k K T).map _ ≫ 𝟙 _) ≫ (L k K T).map _
  rw [Category.comp_id, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp,
    iteratedDelayMap_f]


theorem restrictedDelayGroupIso_naturality (f : A ⟶ B) :
    (res k K).map ((hyperFunctor K T q).map (iteratedDelayMap f w)) ≫
      (restrictedDelayGroupIso k K T B w q r hr).hom =
    (restrictedDelayGroupIso k K T A w q r hr).hom ≫
      (res k K).map ((hyperFunctor K T r).map f) := by
  let g := iteratedDelayMap f w
  let H := hyperFunctor k T q
  have h₁ : (res k K).map ((hyperFunctor K T q).map g) ≫
      (restrictHyperIso k K T q _).hom =
      (restrictHyperIso k K T q _).hom ≫ H.map ((R k K T).map g) :=
    (hypercohomologyRestriction k K T q).hom.naturality g
  have h₂ : (hyperFunctor k T r).map ((R k K T).map f) ≫
      (restrictHyperIso k K T r B).inv =
      (restrictHyperIso k K T r A).inv ≫ (res k K).map ((hyperFunctor K T r).map f) :=
    (hypercohomologyRestriction k K T r).inv.naturality f
  have h₃ : H.map (iteratedDelayMap ((R k K T).map f) w) ≫
      (delayGroupIso (sections k T) ((R k K T).obj B) w q r hr).hom =
      (delayGroupIso (sections k T) ((R k K T).obj A) w q r hr).hom ≫
        (hyperFunctor k T r).map ((R k K T).map f) :=
    delayGroupIso_naturality (sections k T) _ w q r hr
  simp only [restrictedDelayGroupIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc, h₁, Category.assoc, ← H.map_comp_assoc]
  unfold g
  rw [cmp_naturality, H.map_comp, Category.assoc, ← Category.assoc _ _ (restrictHyperIso k K T r B).inv,
    h₃, Category.assoc, h₂]

variable (A)

/-- The shift isomorphism over k respects the action of every scalar in K. -/
theorem restrictedDelayGroupIso_smul (a : K) (x : hypercohomology (iteratedDelay A w) q) :
    let e := restrictedDelayGroupIso k K T A w q r hr
    e.hom (a • x) = a • (show hypercohomology A r from e.hom x) := by
  have he : iteratedDelayMap (a • 𝟙 A) w = a • 𝟙 (iteratedDelay A w) := by
    apply iteratedDelay_ext
    intro n
    rw [iteratedDelayMap_f, HomologicalComplex.smul_f_apply, HomologicalComplex.smul_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.id_f, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have h := restrictedDelayGroupIso_naturality k K T w q r hr (a • 𝟙 A)
  rw [he, hyperFunctor_map_smul_id, hyperFunctor_map_smul_id] at h
  exact ConcreteCategory.congr_hom h x


/-- The K-linear comparison obtained by passing through k. -/
def linearDelayGroupIso :
    hypercohomology (iteratedDelay A w) q ≅ hypercohomology A r :=
  let e := restrictedDelayGroupIso k K T A w q r hr
  let f : hypercohomology (iteratedDelay A w) q ≃ₗ[K] hypercohomology A r :=
    { toFun := fun x => e.hom x
      invFun := fun x => e.inv x
      left_inv := fun x => ConcreteCategory.congr_hom e.hom_inv_id x
      right_inv := fun x => ConcreteCategory.congr_hom e.inv_hom_id x
      map_add' := fun x y => e.hom.hom.map_add x y
      map_smul' := fun a x => restrictedDelayGroupIso_smul k K T A w q r hr a x }
  f.toModuleIso

theorem linearDelayGroupIso_naturality {A : CochainComplex (Sh K T) ℕ} (f : A ⟶ B) :
    (hyperFunctor K T q).map (iteratedDelayMap f w) ≫ (linearDelayGroupIso k K T B w q r hr).hom =
      (linearDelayGroupIso k K T A w q r hr).hom ≫ (hyperFunctor K T r).map f := by
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom (restrictedDelayGroupIso_naturality k K T w q r hr f) x)


/-- Evaluation after a map into the delayed complex. -/
theorem linearDelayGroupIso_apply (f : B ⟶ iteratedDelay A w)
    (x : hypercohomology B q) :
    (linearDelayGroupIso k K T A w q r hr).hom ((hyperFunctor K T q).map f x) =
      (restrictHyperIso k K T r A).inv
        ((delayGroupIso (sections k T) ((R k K T).obj A) w q r hr).hom
          ((hyperFunctor k T q).map ((R k K T).map f ≫ (cmp k K T A w).hom)
            ((restrictHyperIso k K T q B).hom x))) := by
  let H := hyperFunctor k T q
  have hn : (res k K).map ((hyperFunctor K T q).map f) ≫
      (restrictHyperIso k K T q _).hom =
      (restrictHyperIso k K T q B).hom ≫ H.map ((R k K T).map f) :=
    (hypercohomologyRestriction k K T q).hom.naturality f
  have he : (res k K).map ((hyperFunctor K T q).map f) ≫
      (restrictedDelayGroupIso k K T A w q r hr).hom =
      (restrictHyperIso k K T q B).hom ≫
        H.map ((R k K T).map f ≫ (cmp k K T A w).hom) ≫
        (delayGroupIso (sections k T) ((R k K T).obj A) w q r hr).hom ≫
        (restrictHyperIso k K T r A).inv := by
    simp only [restrictedDelayGroupIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc, hn, Category.assoc, H.map_comp, Category.assoc]
  exact ConcreteCategory.congr_hom he x

end
end BinomialPowerSums.VectorSheafScalars
