import BinomialPowerSums.DivisorialRingOpen
import BinomialPowerSums.DivisorialWeightZero

/-! # Comparing ring-valued logarithmic forms to the intrinsic sheaf

The unit on the punctured intersections induces a canonical map from the
ring model to the intrinsic logarithmic complex. It is an isomorphism on
each adapted affine chart, and hence induces an isomorphism after
sheafification. This identification preserves all filtration maps.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior SchemeForms
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (U : Opens X) (b : Option ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

private abbrev gens (n : ℕ) := generators p U (bound b n) n

private abbrev targetTerm (n V) :=
  GeneratedFormSheaf.term (onComplement p U) (onComplementD p U) (gens p U b) n V
private abbrev target (n) :=
  GeneratedFormSheaf.presheaf (onComplement p U) (onComplementD p U) (gens p U b) n
private abbrev targetD (n) :=
  GeneratedFormSheaf.differential (onComplement p U) (onComplementD p U) (gens p U b) n
private abbrev targetComplex :=
  GeneratedFormSheaf.generated (onComplement p U) (onComplementD p U) (gens p U b)
    (onComplementD_squared p U)

private theorem term_image (n V) : targetTerm p U b n V =
    (term (regularAlgebras p) U b n V).map (puncturedUnit p U n V).hom := by
  cases b with
  | none => exact fullTerm_eq_image p U n V
  | some w => exact weightTerm_eq_image p U w n V

/-- Sheafification of the individual form on the punctured open. -/
def comparison (n : ℕ) : presheaf (regularAlgebras p) U b n ⟶ target p U b n where
  app V := ModuleCat.ofHom <| ((puncturedUnit p U n V).hom.comp
    (term (regularAlgebras p) U b n V).subtype).codRestrict _ (fun x => by
      change puncturedUnit p U n V x.val ∈ targetTerm p U b n V
      rw [term_image]
      exact ⟨x.1, x.2, rfl⟩)
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.congr_fun
      ((toSheafify _ (formPresheaf (regularAlgebras p) n)).naturality ((meetFunctor U).map i)) x.1

theorem comparison_d (n : ℕ) : comparison p U b n ≫ targetD p U b n =
    differential (regularAlgebras p) U b n ≫ comparison p U b (n+1) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact CategoryTheory.congr_fun (puncturedUnit_d p U V n) x.1

/-- The comparison before sheafification on the compactification. -/
def compareComplex : complex (regularAlgebras p) U b ⟶ targetComplex p U b :=
  CochainComplex.ofHom (comparison p U b) fun n => by
    rw [complex_d, show (targetComplex p U b).d n (n+1) = targetD p U b n by
      apply CochainComplex.of_d]
    exact comparison_d p U b n

/-- The comparison is an isomorphism on any open with affine cut. -/
theorem comparison_isIso_app {V : Opens X} (hV : IsAffineOpen (V ⊓ U)) (n : ℕ) :
    IsIso ((comparison p U b n).app (op V)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    have hi := ((ConcreteCategory.isIso_iff_bijective _).mp
      (isIso_puncturedUnit p U (op V) hV n)).injective
    exact Subtype.ext (hi (congrArg (fun z : targetTerm p U b n (op V) => z.val) h))
  · intro y
    have hy : y.val ∈ targetTerm p U b n (op V) := y.2
    rw [term_image] at hy
    obtain ⟨a,ha,he⟩ := hy
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩

variable (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))

include h in
theorem compareComplex_isIso : IsIso ((sh K X).map (compareComplex p U b)) := by
  let B := {V : Opens X // Nonempty (Adapted p U V)}
  suffices ∀ n : ℕ, IsIso (((sh K X).map (compareComplex p U b)).f n) by
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  apply BasisSheafification.isIso_of_basis (fun V : B => V.val) (adapted_isBasis p U h)
    (comparison p U b n)
  intro V
  let C := Classical.choice V.property
  apply comparison_isIso_app
  rw [C.cut]
  exact C.affine.basicOpen _

/-- Identification in every fixed weight. -/
def weightIso (w : ℕ) :
    sheafComplex (regularAlgebras p) U (some w) ≅ weightComplex p U w :=
  have := compareComplex_isIso p U (some w) h
  asIso ((sh K X).map (compareComplex p U (some w)))

/-- Identification in full weight. -/
def fullIso :
    sheafComplex (regularAlgebras p) U none ≅ logarithmicComplex p U :=
  have := compareComplex_isIso p U none h
  asIso ((sh K X).map (compareComplex p U none))

/-- At weight zero the restriction agrees with the intrinsic regular comparison. -/
theorem regularHom_weightIso :
    regularHom (regularAlgebras p) U (some 0) ≫ (weightIso p U h 0).hom =
      (regularWeightZeroIso p U h).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change GeneratedFormSheaf.sheafify.map (regular (regularAlgebras p) U (some 0) n) ≫
      GeneratedFormSheaf.sheafify.map (comparison p U (some 0) n) =
    GeneratedFormSheaf.sheafify.map (regularToZero p U n)
  rw [← Functor.map_comp]
  rfl

/-- Increasing the bound in the ring model gives the intrinsic transition. -/
theorem weightIso_transition {v w : ℕ} (hvw : v ≤ w) :
    sheafIncrease (regularAlgebras p) U (below_weight hvw) ≫ (weightIso p U h w).hom =
      (weightIso p U h v).hom ≫ transition p U hvw := by
  apply HomologicalComplex.hom_ext
  intro n
  change GeneratedFormSheaf.sheafify.map (step (regularAlgebras p) U (below_weight hvw) n) ≫
      GeneratedFormSheaf.sheafify.map (comparison p U (some w) n) =
    GeneratedFormSheaf.sheafify.map (comparison p U (some v) n) ≫ _
  unfold transition GeneratedFormSheaf.filtrationMap
  rw [Functor.mapHomologicalComplex_map_f, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Passing to the full lattice commutes with the comparison. -/
theorem weightIso_full (w : ℕ) :
    sheafIncrease (regularAlgebras p) U (below_full (some w)) ≫ (fullIso p U h).hom =
      (weightIso p U h w).hom ≫ weightToLog p U w := by
  apply HomologicalComplex.hom_ext
  intro n
  change GeneratedFormSheaf.sheafify.map (step (regularAlgebras p) U (below_full (some w)) n) ≫
      GeneratedFormSheaf.sheafify.map (comparison p U none n) =
    GeneratedFormSheaf.sheafify.map (comparison p U (some w) n) ≫ _
  unfold weightToLog GeneratedFormSheaf.filtrationMap
  rw [Functor.mapHomologicalComplex_map_f, ← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem weightIso_punctured (w : ℕ) :
    sheafIncrease (regularAlgebras p) U (below_full (some w)) ≫
        (fullIso p U h).hom ≫ fullToPunctured p U =
      (weightIso p U h w).hom ≫ toPunctured p U w := by
  rw [← Category.assoc, weightIso_full, Category.assoc, weightToLog_toPunctured]

end
end BinomialPowerSums.DivisorialLog.RingComplex
