import BinomialPowerSums.VectorSheafImageBoundary
import BinomialPowerSums.KatzOdaConnection
import BinomialPowerSums.VectorImageRestriction

/-! # Scalar compatibility of direct image for nonnegative complexes

The square of direct image and restriction of scalars also commutes
after extension by zero.
-/

namespace BinomialPowerSums.VectorSheafImage
open CategoryTheory CategoryTheory.Functor DerivedOpenDirectImage VectorSheafScalars UniversalExterior
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private abbrev emb := ComplexShape.embeddingUpNat

private theorem fourSquares {C : Type*} [Category* C]
    {A B D E F P T U V : C} {x : A ⟶ B} {y : B ⟶ D} {z : D ⟶ E} {w : E ⟶ F}
    {a : A ⟶ P} {b : P ⟶ T} {c : T ⟶ U} {d : U ⟶ F}
    {u : B ⟶ V} {l : P ⟶ V} {m : V ⟶ E} {n : V ⟶ U}
    (h₁ : x ≫ u = a ≫ l) (h₂ : y ≫ z = u ≫ m)
    (h₃ : m ≫ w = n ≫ d) (h₄ : l ≫ n = b ≫ c) :
    (x ≫ y) ≫ z ≫ w = (a ≫ b) ≫ c ≫ d := by
  rw [Category.assoc, ← Category.assoc y, h₂, Category.assoc, h₃,
    ← Category.assoc, h₁, Category.assoc, ← Category.assoc l, h₄,
    Category.assoc, Category.assoc]

universe u
variable (k K : Type u) [Field k] [Field K] [Algebra k K] {X Y : TopCat.{u}}
  (j : X ⟶ Y) (q : ℤ)
private abbrev rest₀ (T : TopCat.{u}) := restrictVectorSheaves.{u,u} k K T
private abbrev res₀ := ModuleCat.restrictScalars.{u} (algebraMap k K)
set_option maxHeartbeats 650000
local notation "R" => res₀ k K
local notation "P" => rest₀ k K X
local notation "Q" => rest₀ k K Y
local notation "J" => direct K j
local notation "I" => direct k j
variable (A : CochainComplex (Sh K X) ℕ)

private theorem interchange :
    (Q).mapCochainComplexPlus.map ((mapNonnegativeIso J).hom.app A) ≫
        (I).mapCochainComplexPlus.map ((mapNonnegativeIso P).inv.app A) =
      (mapNonnegativeIso Q).inv.app (((J).mapHomologicalComplex (.up ℕ)).obj A) ≫
        (mapNonnegativeIso I).hom.app (((P).mapHomologicalComplex (.up ℕ)).obj A) := by
  let U := ((J).mapHomologicalComplex (.up ℕ)).obj A
  let V := ((P).mapHomologicalComplex (.up ℕ)).obj A
  let W := ((Q).mapHomologicalComplex (.up ℕ)).obj U
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n =>
    exact ((Q).map_isZero (U.isZero_extend_X emb _ (fun i => by change (i:ℤ) ≠ _; omega))).eq_of_src _ _
  | ofNat n =>
    let a := A.extendXIso emb (i := n) rfl
    let u := U.extendXIso emb (i := n) rfl
    let v := V.extendXIso emb (i := n) rfl
    let w := W.extendXIso emb (i := n) rfl
    change (Q).map (u.hom ≫ (J).map a.inv) ≫ (I).map ((P).map a.hom ≫ v.inv) =
      ((Q).map u.hom ≫ w.inv) ≫ w.hom ≫ (I).map v.inv
    rw [(Q).map_comp, (I).map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    let z := (Q).mapIso ((J).mapIso a)
    change (Q).map u.hom ≫ z.inv ≫ z.hom ≫ (I).map v.inv = _
    rw [Iso.inv_hom_id_assoc]

/-- Restriction of the natural comparison to the smaller field. -/
theorem hyperComparison_restrict :
    (R).map ((hyperComparison K j q).app A) ≫ (restrictHyperIso k K X q A).hom =
      (restrictHyperIso k K Y q (((J).mapHomologicalComplex (.up ℕ)).obj A)).hom ≫
        (hyperComparison k j q).app (((P).mapHomologicalComplex (.up ℕ)).obj A) := by
  let H := derived k Y q
  let T := derived K Y q
  let a := (extendNonnegative (Sh K X)).obj A
  let b := (extendNonnegative (Sh K Y)).obj (((J).mapHomologicalComplex (.up ℕ)).obj A)
  let c := (extendNonnegative (Sh k X)).obj (((P).mapHomologicalComplex (.up ℕ)).obj A)
  have hJ : (R).map (T.map ((mapNonnegativeIso J).hom.app A)) ≫
      (derivedRestriction k K Y q).hom.app ((J).mapCochainComplexPlus.obj a) =
        (derivedRestriction k K Y q).hom.app b ≫
          H.map ((Q).mapCochainComplexPlus.map ((mapNonnegativeIso J).hom.app A)) :=
    (derivedRestriction k K Y q).hom.naturality _
  have hP : (comparison k j q).app ((P).mapCochainComplexPlus.obj a) ≫
      (derived k X q).map ((mapNonnegativeIso P).inv.app A) =
        H.map ((I).mapCochainComplexPlus.map ((mapNonnegativeIso P).inv.app A)) ≫
          (comparison k j q).app c :=
    ((comparison k j q).naturality _).symm
  change (R).map (T.map ((mapNonnegativeIso J).hom.app A) ≫ (comparison K j q).app a) ≫
      (derivedRestriction k K X q).hom.app a ≫ (derived k X q).map ((mapNonnegativeIso P).inv.app A) =
    ((derivedRestriction k K Y q).hom.app b ≫
      H.map ((mapNonnegativeIso Q).inv.app (((J).mapHomologicalComplex (.up ℕ)).obj A))) ≫
        H.map ((mapNonnegativeIso I).hom.app (((P).mapHomologicalComplex (.up ℕ)).obj A)) ≫
          (comparison k j q).app c
  rw [(R).map_comp]
  have h4 := congrArg H.map (interchange k K j A)
  rw [H.map_comp, H.map_comp] at h4
  exact fourSquares hJ (comparison_restrict k K j q a) hP h4

end
end BinomialPowerSums.VectorSheafImage

/-! # Comparing a shifted exact sequence with a Katz–Oda sequence

For a map to the termwise direct image of a Katz–Oda sequence, the
quotient map determines the comparison with the Gauss–Manin connection.
The scalar restriction from the rational function field to the rationals
is part of this comparison.
-/

namespace BinomialPowerSums.VectorSheafImage
open CategoryTheory TopologicalSpace Opposite UniversalExterior DerivedOpenDirectImage
open ParameterCotangent VectorSheafScalars DivisorialLog HypercohomologyExact
noncomputable section
local notation "K" => RatFunc ℚ
variable {X Y : TopCat.{0}} (j : X ⟶ Y) (q : ℤ)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private abbrev restrict := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
private abbrev lower (T : TopCat.{0}) :=
  (restrictVectorSheaves ℚ K T).mapHomologicalComplex (.up ℕ)
private abbrev push (k : Type) [Field k] := (direct k j).mapHomologicalComplex (.up ℕ)

variable {A : CochainComplex (Sh K Y) ℕ} {V : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K}
  (g : A ⟶ (push j K).obj (fromAlgebraPresheaf V))

/-- The corresponding map between the relative complexes over the
rational numbers. -/
abbrev lowerMap :
    (lower Y).obj A ⟶ (push j ℚ).obj (relativeOverBase (k := ℚ) V) :=
  (lower Y).map g ≫ (push j ℚ).map (relativeOverBaseIso (k := ℚ) V).inv

/-- Cohomology of g followed by direct image comparison. -/
abbrev onGroups :=
  (hyperFunctor K Y q).map g ≫ (hyperComparison K j q).app (fromAlgebraPresheaf V)

/-- The same comparison on cohomology of the relative term of the
Katz–Oda sequence. -/
abbrev onBaseGroups :=
  (hyperFunctor ℚ Y q).map (lowerMap j g) ≫
    (hyperComparison ℚ j q).app (relativeOverBase (k := ℚ) V)

/-- The scalar comparison commutes with direct image followed by the
identification with the relative Katz–Oda term. -/
theorem lowerMap_groups :
    restrict.map (onGroups j q g) ≫ (relativeHyperIso V q).hom =
      (restrictHyperIso ℚ K Y q A).hom ≫ onBaseGroups j q g := by
  let W := fromAlgebraPresheaf V
  let B := (push j K).obj W
  let b := (relativeOverBaseIso (k := ℚ) V).inv
  let H := hyperFunctor ℚ Y q
  have h₁ : restrict.map ((hyperFunctor K Y q).map g) ≫ (restrictHyperIso ℚ K Y q B).hom =
      (restrictHyperIso ℚ K Y q A).hom ≫ H.map ((lower Y).map g) :=
    (hypercohomologyRestriction ℚ K Y q).hom.naturality g
  have h₂ := hyperComparison_restrict ℚ K j q W
  have h₃ : (hyperComparison ℚ j q).app ((lower X).obj W) ≫ (hyperFunctor ℚ X q).map b =
      H.map ((push j ℚ).map b) ≫ (hyperComparison ℚ j q).app (relativeOverBase (k := ℚ) V) :=
    ((hyperComparison ℚ j q).naturality b).symm
  change restrict.map ((hyperFunctor K Y q).map g ≫ (hyperComparison K j q).app W) ≫
      (restrictHyperIso ℚ K X q W).hom ≫ (hyperFunctor ℚ X q).map b =
    (restrictHyperIso ℚ K Y q A).hom ≫ H.map ((lower Y).map g ≫ (push j ℚ).map b) ≫
      (hyperComparison ℚ j q).app (relativeOverBase (k := ℚ) V)
  rw [restrict.map_comp, Category.assoc, ← Category.assoc _ _ ((hyperFunctor ℚ X q).map b),
    h₂, Category.assoc, h₃, ← Category.assoc, h₁, H.map_comp]
  simp only [Category.assoc]

variable {Z B : CochainComplex (Sh ℚ Y) ℕ} (E : Z ≅ (lower Y).obj A)
  {i : degreeDelay Z ⟶ B} {p : B ⟶ Z} {hip : i ≫ p = 0}

/-- Scalar comparison for a chosen sheaf model Z of the restricted relative
complex. -/
def scalarModelIso : restrict.obj (hypercohomology A q) ≅ hypercohomology Z q :=
  restrictHyperIso ℚ K Y q A ≪≫ (hyperFunctor ℚ Y q).mapIso E.symm

variable (hV : (katzOdaSequence V).ShortExact)
  (hT : (ShortComplex.mk i p hip).ShortExact)
  (hL : ((katzOdaSequence V).map (push j ℚ)).ShortExact)
  (φ : ShortComplex.mk i p hip ⟶ (katzOdaSequence V).map (push j ℚ))
  (hφ : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n)
  (hg : φ.τ₃ = E.hom ≫ lowerMap j g)

include hg in
theorem scalarModel_groups :
    restrict.map (onGroups j q g) ≫ (relativeHyperIso V q).hom =
      (scalarModelIso q E).hom ≫ (hyperFunctor ℚ Y q).map φ.τ₃ ≫
        (hyperComparison ℚ j q).app (relativeOverBase (k := ℚ) V) := by
  let H := hyperFunctor ℚ Y q
  rw [lowerMap_groups, hg, H.map_comp]
  simp only [scalarModelIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← H.map_comp_assoc, Iso.inv_hom_id, H.map_id, Category.id_comp]

open RelativePeriodAlgebra PeriodSubquotient
attribute [local instance] rationalParameter

private theorem transport_horizontal {M N : ModuleCat.{0} K} {P Q : ModuleCat.{0} ℚ}
    (e : restrict.obj M ≅ P) (i : restrict.obj N ≅ Q)
    (f : M ⟶ N) (a : P ⟶ Q) (d : P ⟶ P) (b : Q ⟶ Q)
    (hf : restrict.map f ≫ i.hom = e.hom ≫ a) (ha : d ≫ a = a ≫ b)
    (D : Connection K M) (T : Connection K N)
    (hD : ∀ x, e.hom (D.deriv x) = d (e.hom x))
    (hT : ∀ x, T.deriv x = i.inv (b (i.hom x))) :
    D.Horizontal T f.hom := by
  have he (x : M) : i.hom (f x) = a (e.hom x) :=
    ConcreteCategory.congr_hom hf x
  intro x
  have h : i.hom (f (D.deriv x)) = b (i.hom (f x)) := by
    rw [he, he, hD]
    exact ConcreteCategory.congr_hom ha (e.hom x)
  exact (ConcreteCategory.congr_hom i.hom_inv_id (f (D.deriv x))).symm.trans
    ((congrArg (fun t => i.inv t) h).trans (hT (f x)).symm)

set_option maxHeartbeats 1250000
include hL hφ in
private theorem scalar_boundary_comm :
    let a := (hyperFunctor ℚ Y q).map φ.τ₃ ≫
      (hyperComparison ℚ j q).app (relativeOverBase (k := ℚ) V)
    boundary (sections ℚ Y) q hT (shiftDelayIso Z) ≫ a =
      a ≫ katzOdaBoundaryOfExact hV q :=
  delay_comparison ℚ j q hV hT hL φ hφ

include hg hφ hL in
/-- Horizontality for a comparison with the ordinary Katz–Oda connection,
computed directly from the comparison of the two exact sequences. -/
theorem katzOda_horizontal (D : Connection K (hypercohomology A q))
    (hD : ∀ x, (scalarModelIso q E).hom (D.deriv x) =
      boundary (sections ℚ Y) q hT (shiftDelayIso Z) ((scalarModelIso q E).hom x)) :
    D.Horizontal (katzOdaConnectionOfExact hV q) (onGroups j q g).hom :=
  transport_horizontal (scalarModelIso q E) (relativeHyperIso V q)
    (onGroups j q g) ((hyperFunctor ℚ Y q).map φ.τ₃ ≫
      (hyperComparison ℚ j q).app (relativeOverBase (k := ℚ) V))
    (boundary (sections ℚ Y) q hT (shiftDelayIso Z)) (katzOdaBoundaryOfExact hV q)
    (scalarModel_groups j q g E φ hg) (scalar_boundary_comm j q hV hT hL φ hφ)
    D (katzOdaConnectionOfExact hV q) hD (fun _ => rfl)

end
end BinomialPowerSums.VectorSheafImage
