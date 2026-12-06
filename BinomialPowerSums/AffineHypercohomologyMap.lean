import BinomialPowerSums.AffineDerivedSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The map from affine coordinate cohomology to sheaf hypercohomology

Extension by zero to negative degrees commutes with global sections.
Consequently the source of the derived-sections comparison in degree
`q ≥ 0` is the ordinary cohomology of the chart's coordinate complex.
-/

namespace BinomialPowerSums.AffineRegular

open CategoryTheory CategoryTheory.Limits
open RelativeTopDeRham RelativePeriodAlgebra
noncomputable section

universe u
variable {K A : Type u} [Field K] [CommRing A]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

private abbrev emb := ComplexShape.embeddingUpNat
private abbrev Γ := globalSectionsFunctor K A
private abbrev sectionsComplex (F : CochainComplex (VectorSheaf K A) ℕ) :=
  (Γ.mapHomologicalComplex (.up ℕ)).obj F

private def extendSectionsXIso (F : CochainComplex (VectorSheaf K A) ℕ) (q : ℤ) :
    Γ.obj ((F.extend emb).X q) ≅ ((sectionsComplex F).extend emb).X q :=
  match q with
  | .ofNat n =>
    Γ.mapIso (F.extendXIso emb (i := n) rfl) ≪≫ ((sectionsComplex F).extendXIso emb (i := n) rfl).symm
  | .negSucc n =>
    let h (i : ℕ) : emb.f i ≠ Int.negSucc n := by change (i : ℤ) ≠ _; omega
    (Γ.map_isZero (F.isZero_extend_X emb _ h)).iso ((sectionsComplex F).isZero_extend_X emb _ h)

private theorem transport_square {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X Y X' Y' : C} {X'' Y'' : D} (a : X' ≅ X) (b : Y' ≅ Y)
    (a' : X'' ≅ G.obj X) (b' : Y'' ≅ G.obj Y) (f : X ⟶ Y) :
    (G.map a.hom ≫ a'.inv) ≫ (a'.hom ≫ G.map f ≫ b'.inv) =
      G.map (a.hom ≫ f ≫ b.inv) ≫ G.map b.hom ≫ b'.inv := by
  simp [Category.assoc]

/-- The global section functor commutes with extension of a nonnegative
complex by zero in negative degrees. -/
def extendSectionsIso (F : CochainComplex (VectorSheaf K A) ℕ) :
    (Γ.mapHomologicalComplex (.up ℤ)).obj (F.extend emb) ≅ (sectionsComplex F).extend emb := by
  refine HomologicalComplex.Hom.isoOfComponents (extendSectionsXIso F) ?_
  rintro i _ rfl
  cases i with
  | negSucc n =>
    apply (Γ.map_isZero (F.isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega))).eq_of_src
  | ofNat n =>
    change (Γ.map (F.extendXIso emb (i := n) rfl).hom ≫
      ((sectionsComplex F).extendXIso emb (i := n) rfl).inv) ≫ _ =
      Γ.map ((F.extend emb).d _ _) ≫ (Γ.map (F.extendXIso emb (i := n+1) rfl).hom ≫
        ((sectionsComplex F).extendXIso emb (i := n+1) rfl).inv)
    rw [F.extend_d_eq emb (i := n) (j := n+1) rfl rfl,
      (sectionsComplex F).extend_d_eq emb (i' := Int.ofNat n) (j' := Int.ofNat n + 1) (i := n) (j := n+1) rfl rfl]
    exact transport_square Γ _ _ _ _ (F.d n (n+1))

/-- Cohomology of the ordinary-section object in the derived category is
ordinary cohomology of the nonnegative section complex. -/
def ordinarySectionsCohomologyIso (F : CochainComplex (VectorSheaf K A) ℕ) (q : ℕ) :
    (DerivedCategory.homologyFunctor _ (q : ℤ)).obj (ordinarySectionsObject F).obj ≅
      (sectionsComplex F).homology q := by
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} K) (.up ℤ) (q : ℤ)
  let Z := F.extend emb
  let M := (Γ.mapHomologicalComplex (.up ℤ)).obj Z
  exact (DerivedCategory.homologyFunctorFactorsh (ModuleCat.{u} K) (q : ℤ)).app _ ≪≫
    H.mapIso ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app Z) ≪≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} K) (.up ℤ) (q : ℤ)).app M ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℤ) (q : ℤ)).mapIso (extendSectionsIso F) ≪≫
    (sectionsComplex F).extendHomologyIso emb (j' := (q : ℤ)) (j := q) rfl

/-- The algebraic relative de Rham complex of the chart in the given frame. -/
abbrev chartAlgebraComplex {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d) :=
  algebraComplex (fun i => fiberDerivative (polarPolynomial B) (e.symm i))
    (fun _ _ => fiber_fiber_commute _ _ _) (fun j : Fin c => e (.inr j))
    (fun j => RelativeTopDeRham.coordinate B (.inr j)) (frame_tangent_coordinate B e)

/-- The canonical map displayed with the actual algebraic coordinate cohomology
as source and the derived sheaf hypercohomology as target. -/
def chartCohomologyComparison {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)
    (q : ℕ) :
    (chartAlgebraComplex B e).homology q ⟶
      hypercohomology (chartSheafComplex B e) q := by
  exact (HomologicalComplex.homologyFunctor _ (.up ℕ) q).map (chartGlobalComplexIso B e).hom ≫
    (ordinarySectionsCohomologyIso (chartSheafComplex B e) q).inv ≫
    comparisonOnCohomology (chartSheafComplex B e) q

/-- In positive top degree the next differential vanishes: there is no
increasing wedge index of length exceeding the rank of the coordinate frame. -/
def chartTopQuotientIso {t c n : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin (n+1)) :
    (chartAlgebraComplex B e).homology (n+1) ≅
      ModuleCat.of K (FrameForms B e (n+1) ⧸ LinearMap.range (frameD B e n)) := by
  let C := chartAlgebraComplex B e
  let S := C.sc' n (n+1) (n+2)
  have hg : S.g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    funext v
    exact False.elim <| by
      have h := Fintype.card_le_of_injective v v.injective
      simp only [Fintype.card_fin] at h
      omega
  let a := C.homologyIsoSc' n (n+1) (n+2)
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl))
  let b := S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso
  have hf : S.f.hom = frameD B e n := by
    change ((chartAlgebraComplex B e).d n (n+1)).hom = _
    simp only [chartAlgebraComplex, algebraComplex, CochainComplex.of_d]
    rfl
  exact a ≪≫ b ≪≫ (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range hf)).toModuleIso

/-- From the paper's divergence quotient to true relative sheaf hypercohomology
in the degree of the volume form. -/
def openTopComparison {t c n : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin (n+1)) :
    ModuleCat.of K (OpenTop B) ⟶ hypercohomology (chartSheafComplex B e) (n+1 : ℕ) :=
  (affineTopCohomologyEquiv B e).toModuleIso.inv ≫ (chartTopQuotientIso B e).inv ≫
    chartCohomologyComparison B e (n+1)

end
end BinomialPowerSums.AffineRegular
