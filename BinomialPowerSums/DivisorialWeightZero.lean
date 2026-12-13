import BinomialPowerSums.DivisorialRegularForms
import BinomialPowerSums.DivisorialAffineForms
import BinomialPowerSums.DivisorialAdaptedBasis
import BinomialPowerSums.BasisQuasiIso

/-! # Weight zero of the logarithmic de Rham complex

Restriction of regular forms factors through weight zero on every open.
On an adapted chart it is bijective. The sheafified map identifies the
entire ordinary de Rham complex of the compactification with weight zero.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GeneratedFormSheaf UniversalExterior
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

private abbrev A := SchemeForms.regularAlgebras p
private abbrev M := (Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op
private abbrev W₀ (n : ℕ) :=
  presheaf (onComplement p U) (onComplementD p U) (generators p U 0) n

private def ρ (V : (Opens X)ᵒᵖ) : V ⟶ puncturedOpen U V :=
  (homOfLE (show (puncturedOpen U V).unop ≤ V.unop by
    change U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop) ≤ V.unop
    rw [Opens.functor_map_eq_inf]
    exact inf_le_left)).op

private def restrictToOpen (n : ℕ) : formPresheaf (A p) n ⟶ onComplement p U n where
  app V := (formPresheaf (A p) n).map (ρ U V) ≫ puncturedUnit p U n V
  naturality V W i := by
    let F := formPresheaf (A p) n
    have h : F.map ((M U).map i) ≫ puncturedUnit p U n W =
        puncturedUnit p U n V ≫ (onComplement p U n).map i :=
      (toSheafify _ F).naturality ((M U).map i)
    rw [Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
    rfl

private theorem restrict_mem (n : ℕ) (V : (Opens X)ᵒᵖ) (x : (formPresheaf (A p) n).obj V) :
    Member (onComplement p U) (onComplementD p U) (generators p U 0) n V
      ((restrictToOpen p U n).app V x) := by
  refine Member.generator _ _ _ ⟨pullForm (toPuncturedRing p U V) n x, ?_, rfl⟩
  rw [ringWeight_zero]
  exact ⟨x, rfl⟩

/-- Restriction to the complement, valued in the weight-zero presheaf. -/
def regularToZero (n : ℕ) : formPresheaf (A p) n ⟶ W₀ p U n where
  app V := ModuleCat.ofHom (((restrictToOpen p U n).app V).hom.codRestrict _
    (restrict_mem p U n V))
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.congr_fun ((restrictToOpen p U n).naturality i) x

private theorem regularToZero_d (n : ℕ) :
    regularToZero p U n ≫ differential (onComplement p U) (onComplementD p U) (generators p U 0) n =
      presheafDifferential (A p) n ≫ regularToZero p U (n+1) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hd : (restrictToOpen p U n).app V ≫ (onComplementD p U n).app V =
      (presheafDifferential (A p) n).app V ≫ (restrictToOpen p U (n+1)).app V := by
    change ((formPresheaf (A p) n).map (ρ U V) ≫ puncturedUnit p U n V) ≫ _ =
      _ ≫ ((formPresheaf (A p) (n+1)).map (ρ U V) ≫ puncturedUnit p U (n+1) V)
    rw [Category.assoc, puncturedUnit_d, ← Category.assoc, ← Category.assoc,
      ← (presheafDifferential (A p) n).naturality (ρ U V)]
    rfl
  exact CategoryTheory.congr_fun hd x

/-- The canonical restriction is an isomorphism of presheaf values at
each adapted chart. -/
theorem regularToZero_isIso_app {V : Opens X} (C : Adapted p U V) (n : ℕ) :
    IsIso ((regularToZero p U n).app (op V)) := by
  have hcut : IsAffineOpen (V ⊓ U) := by rw [C.cut]; exact C.affine.basicOpen _
  have hi := ((ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_puncturedUnit p U (op V) hcut n)).injective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    exact C.pullForm_injective n (hi (congrArg (fun z : (W₀ p U n).obj (op V) => z.val) h))
  · intro y
    obtain ⟨a, ha, hy⟩ := (member_iff_generator p U 0 n (op V) y.1).mp y.2
    rw [ringWeight_zero] at ha
    obtain ⟨x, rfl⟩ := ha
    exact ⟨x, Subtype.ext hy⟩

/-- On the compactification, the ordinary relative de Rham complex is
canonically isomorphic to the first term of the logarithmic filtration. -/
def regularWeightZeroIso (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V)) :
    sheafDeRhamComplex p ≅ weightComplex p U 0 := by
  let B := {V : Opens X // Nonempty (Adapted p U V)}
  have hi (n : ℕ) : IsIso (sheafify.map (regularToZero p U n)) :=
    BasisSheafification.isIso_of_basis (fun V : B => V.val) (adapted_isBasis p U h)
      (regularToZero p U n) (fun V => regularToZero_isIso_app p U (Classical.choice V.property) n)
  refine HomologicalComplex.Hom.isoOfComponents (fun n => asIso (sheafify.map (regularToZero p U n))) ?_
  rintro n j rfl
  rw [fromAlgebraPresheaf_d]
  unfold weightComplex complex
  have hd : (generated (onComplement p U) (onComplementD p U) (generators p U 0)
      (onComplementD_squared p U)).d n (n+1) =
      differential (onComplement p U) (onComplementD p U) (generators p U 0) n := by
    apply CochainComplex.of_d
  rw [Functor.mapHomologicalComplex_obj_d, hd]
  have he := congrArg ((sheafify (K := K) (X := TopCat.of X)).map) (regularToZero_d p U n)
  rw [Functor.map_comp, Functor.map_comp] at he
  exact he

end
end BinomialPowerSums.DivisorialLog
