import BinomialPowerSums.AffineHypercohomologyAll
import BinomialPowerSums.AffineSheafConnection
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # The parameter derivative on derived global sections

After restriction to the constant field, the coefficientwise parameter
derivative is a linear map of the relative de Rham complex of sheaves.
Applying derived global sections to that map constructs its action on
hypercohomology. Naturality of the derived-functor unit compares it with
the same derivative acting on ordinary global sections.
-/

namespace BinomialPowerSums.AffineRegular
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open RelativeTopDeRham RelativePeriodAlgebra AffineCechLifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] HasDerivedCategory.standard
variable {K A : Type} [Field K] [CharZero K] [CommRing A]

/-- Restriction of a vector sheaf to the constant field of rational numbers. -/
abbrev rationalSheaves (K A : Type) [Field K] [CharZero K] [CommRing A] :
    VectorSheaf K A ⥤ VectorSheaf ℚ A :=
  sheafCompose _ (ModuleCat.restrictScalars (algebraMap ℚ K))

instance rationalSheaves_additive : (rationalSheaves K A).Additive where
  map_add := rfl

/-- Acyclicity on principal covers is unchanged on restricting the scalars
of a sheaf: the sections, restrictions, sums, and integral signs agree. -/
theorem principal_acyclic_restrictRational (F : VectorSheaf K A)
    (h : AcyclicOnPrincipalCovers F) : AcyclicOnPrincipalCovers ((rationalSheaves K A).obj F) := by
  intro b ι _ f cover n a ha
  exact h b ι f cover n a ha

/-- Restrict the complex to rational vector sheaves before applying the parameter derivative. -/
abbrev rationalComplex (F : CochainComplex (VectorSheaf K A) ℕ) :=
  ((rationalSheaves K A).mapHomologicalComplex (.up ℕ)).obj F

variable [Differential K] {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)

private def ratMorphism (M : ModuleCat ℚ) (f : M →+ M) : M ⟶ M :=
  ModuleCat.ofHom f.toRatLinearMap

private abbrev AdditiveOnOpens (F : VectorSheaf K A) :=
  ∀ U, F.obj.obj U →+ F.obj.obj U

private def RespectsRestriction (F : VectorSheaf K A) (D : AdditiveOnOpens F) : Prop :=
  ∀ ⦃U V⦄ (i : U ⟶ V) (w : F.obj.obj U), F.obj.map i (D U w) = D V (F.obj.map i w)

private def rationalSheafEnd (F : VectorSheaf K A) (D : AdditiveOnOpens F)
    (hD : RespectsRestriction F D) : (rationalSheaves K A).obj F ⟶ (rationalSheaves K A).obj F where
  hom := { app := fun U ↦ ratMorphism (((rationalSheaves K A).obj F).obj.obj U) (D U)
           naturality := fun _ _ i ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ (hD i s).symm }

omit [Differential K] in
private theorem rationalSheafEnd_square {F G : VectorSheaf K A} (d : F ⟶ G)
    (D : AdditiveOnOpens F) (E : AdditiveOnOpens G)
    (hD : RespectsRestriction F D) (hE : RespectsRestriction G E)
    (h : ∀ U (w : F.obj.obj U), d.hom.app U (D U w) = E U (d.hom.app U w)) :
    rationalSheafEnd F D hD ≫ (rationalSheaves K A).map d =
      (rationalSheaves K A).map d ≫ rationalSheafEnd G E hE := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext (LinearMap.ext (h U))

private abbrev chartTerm (k : ℕ) := formSheaf K
  (fun j : Fin c ↦ e (.inr j)) (fun j ↦ RelativeTopDeRham.coordinate B (.inr j)) k

private def chartSectionEnd (k : ℕ) : AdditiveOnOpens (chartTerm B e k) :=
  fun U ↦ (chartSectionConnection B e k U.unop).deriv

omit [CharZero K] in
private theorem chartSectionEnd_res (k : ℕ) :
    RespectsRestriction (chartTerm B e k) (chartSectionEnd B e k) :=
  fun _ _ i x ↦ sectionConnection_restrict _ (fun j : Fin c ↦ e (.inr j)) _ (parameter_algebraMap (polarPolynomial B))
    (fun j : Fin c ↦ parameter_coordinate (polarPolynomial B) (.inr j)) k i.unop x

/-- The coefficientwise parameter derivative as an endomorphism of
the sheaf of rational vector spaces of the relative forms. -/
def chartParameterSheafMap (k : ℕ) :
    (rationalSheaves K (OpenRing B)).obj (chartTerm B e k) ⟶ (rationalSheaves K (OpenRing B)).obj (chartTerm B e k) :=
  rationalSheafEnd _ (chartSectionEnd B e k) (chartSectionEnd_res B e k)

private abbrev chartSheafD (k : ℕ) :=
  sheafD (fun i ↦ fiberDerivative (polarPolynomial B) (e.symm i)) _ _ (frame_tangent_coordinate B e) k

omit [CharZero K] [Differential K] in
private theorem chartD_eq (k : ℕ) :
    (chartSheafComplex B e).d k (k+1) = chartSheafD B e k :=
  CochainComplex.of_d _ (chartSheafD B e) k

omit [CharZero K] in
private theorem chartSectionEnd_d (k : ℕ) (U) (w : (chartTerm B e k).obj.obj U) :
    (chartSheafD B e k).hom.app U (chartSectionEnd B e k U w) =
      chartSectionEnd B e (k+1) U ((chartSheafD B e k).hom.app U w) := by
  let P := polarPolynomial B
  let D := fun i : Fin d ↦ fiberDerivative P (e.symm i)
  let normal := fun j : Fin c ↦ e (.inr j)
  let x := fun j : Fin c ↦ RelativeTopDeRham.coordinate B (.inr j)
  have h : (chartSectionConnection B e k U.unop).Horizontal (chartSectionConnection B e (k+1) U.unop)
      (moduleD D normal x (frame_tangent_coordinate B e) k U.unop) :=
    sectionConnection_differential (K := K) (A := OpenRing B)
      (parameterDerivative P) normal x (parameter_algebraMap P)
      (fun j : Fin c ↦ parameter_coordinate P (.inr j)) D
      (fun i : Fin d ↦ parameter_fiber_commute P (e.symm i))
      (frame_tangent_coordinate B e) k U.unop
  exact h w

private theorem chartParameter_comm (k : ℕ) :
    chartParameterSheafMap B e k ≫ (rationalSheaves K (OpenRing B)).map (chartSheafD B e k) =
      (rationalSheaves K (OpenRing B)).map (chartSheafD B e k) ≫ chartParameterSheafMap B e (k+1) :=
  rationalSheafEnd_square (chartSheafD B e k) (chartSectionEnd B e k) (chartSectionEnd B e (k+1))
    (chartSectionEnd_res B e k) (chartSectionEnd_res B e (k+1)) (chartSectionEnd_d B e k)

/-- The sheafwise parameter derivative is a morphism of the whole rational
relative de Rham complex. -/
def chartParameterCochainMap :
    rationalComplex (chartSheafComplex B e) ⟶ rationalComplex (chartSheafComplex B e) :=
  CochainComplex.ofHom (X := rationalComplex (chartSheafComplex B e))
    (Y := rationalComplex (chartSheafComplex B e)) (fun k ↦ chartParameterSheafMap B e k) (fun k ↦
      (congrArg (fun g ↦ chartParameterSheafMap B e k ≫ (rationalSheaves K (OpenRing B)).map g) (chartD_eq B e k)).trans
        ((chartParameter_comm B e k).trans (congrArg
          (fun g ↦ (rationalSheaves K (OpenRing B)).map g ≫ chartParameterSheafMap B e (k+1)) (chartD_eq B e k).symm)))

section Naturality
universe u
variable {k R : Type u} [Field k] [CommRing R]
variable {F G : CochainComplex (VectorSheaf k R) ℕ}
private abbrev boundedMap (f : F ⟶ G) : boundedSheafComplex F ⟶ boundedSheafComplex G :=
  ObjectProperty.homMk (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)

private abbrev homotopySectionsMap (f : F ⟶ G) :=
  (HomotopyCategory.Plus.quotient _).map (boundedMap f)

/-- The map on hypercohomology induced by a map of sheaf complexes. -/
def derivedCohomologyMap (f : F ⟶ G) (n : ℤ) : hypercohomology F n ⟶ hypercohomology G n :=
  (DerivedCategory.homologyFunctor (ModuleCat k) n).map
    (((DerivedCategory.Plus.Qh ⋙ (globalSectionsFunctor k R).rightDerivedFunctorPlus).map (homotopySectionsMap f)).hom)

/-- The corresponding map on the cohomology of the ordinary section object. -/
def ordinaryCohomologyMap (f : F ⟶ G) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj (ordinarySectionsObject F).obj ⟶
    (DerivedCategory.homologyFunctor _ n).obj (ordinarySectionsObject G).obj :=
  (DerivedCategory.homologyFunctor (ModuleCat k) n).map
    ((((globalSectionsFunctor k R).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map (homotopySectionsMap f)).hom)

theorem comparisonOnCohomology_natural (f : F ⟶ G) (n : ℤ) :
    ordinaryCohomologyMap f n ≫ comparisonOnCohomology G n =
      comparisonOnCohomology F n ≫ derivedCohomologyMap f n := by
  unfold ordinaryCohomologyMap comparisonOnCohomology derivedCohomologyMap
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg
  exact congrArg (fun ψ ↦ ψ.hom)
    ((globalSectionsFunctor k R).rightDerivedFunctorPlusUnit.naturality (homotopySectionsMap f))

end Naturality

/-- The rational affine comparison is an isomorphism in every cohomological
degree. Its canonical map intertwines the two parameter actions. -/
theorem chartParameter_derivedComparison (q : ℤ) :
    IsIso (comparisonOnCohomology (rationalComplex (chartSheafComplex B finSumFinEquiv)) q) ∧
    ordinaryCohomologyMap (chartParameterCochainMap B finSumFinEquiv) q ≫
      comparisonOnCohomology (rationalComplex (chartSheafComplex B finSumFinEquiv)) q =
    comparisonOnCohomology (rationalComplex (chartSheafComplex B finSumFinEquiv)) q ≫
      derivedCohomologyMap (chartParameterCochainMap B finSumFinEquiv) q :=
  ⟨isIso_comparisonOnCohomology_of_principal_acyclic _ (fun n ↦
      principal_acyclic_restrictRational _ (chart_acyclicOnPrincipalCovers B n)) q,
    comparisonOnCohomology_natural _ _⟩
end
end BinomialPowerSums.AffineRegular
