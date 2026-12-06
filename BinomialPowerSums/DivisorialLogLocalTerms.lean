import BinomialPowerSums.DivisorialLogGenerators
import BinomialPowerSums.DivisorialFullComplex
import BinomialPowerSums.DivisorialLogDirectImage

/-! # Realizing the full logarithmic lattice on each open
The ring lattice maps onto the presheaf term. When the unit into the sheaf of
forms on the intersection is injective, this is a linear isomorphism onto the
logarithmic term. The construction commutes with the ambient inclusions.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite GeneratedFormSheaf UniversalExterior
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

abbrev puncturedOpen (V : (Opens X)ᵒᵖ) := (Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op.obj V
private abbrev R := SchemeForms.regularAlgebras p

/-- Restriction from an open to its intersection with the complement. -/
def toPuncturedRing (V : (Opens X)ᵒᵖ) : (R p).obj V →ₐ[K] (R p).obj (puncturedOpen U V) :=
  ((R p).map (homOfLE (show (puncturedOpen U V).unop ≤ V.unop by
    change U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop) ≤ V.unop
    rw [Opens.functor_map_eq_inf]
    exact inf_le_left)).op).hom

abbrev puncturedUnit (n : ℕ) (V : (Opens X)ᵒᵖ) :=
  (toSheafify (Opens.grothendieckTopology (TopCat.of X)) (formPresheaf (R p) n)).app (puncturedOpen U V)

abbrev fullTerm (n : ℕ) (V : (Opens X)ᵒᵖ) :=
  term (onComplement p U) (onComplementD p U) (fun m => generators p U m m) n V

/-- The full presheaf of logarithmic forms is exactly the image of the ring lattice. -/
theorem fullTerm_eq_image (n : ℕ) (V : (Opens X)ᵒᵖ) :
    fullTerm p U n V = (ringWeight (toPuncturedRing p U V) n n).map (puncturedUnit p U n V).hom := by
  rw [show fullTerm p U n V = _ from fullTerm_eq p U n V]
  ext a
  exact member_iff_generator p U n n V a

/-- The canonical linear identification wherever the unfiltered sheafification unit is injective. -/
def fullTermEquiv (n : ℕ) (V : (Opens X)ᵒᵖ) (h : Function.Injective (puncturedUnit p U n V)) :
    ringWeight (toPuncturedRing p U V) n n ≃ₗ[K] fullTerm p U n V := by
  let W := ringWeight (toPuncturedRing p U V) n n
  exact (W.equivMapOfInjective (puncturedUnit p U n V).hom h).trans
    (LinearEquiv.ofEq _ _ (fullTerm_eq_image p U n V).symm)

@[simp] theorem fullTermEquiv_val (n : ℕ) (V : (Opens X)ᵒᵖ) (h) (x) :
    (fullTermEquiv p U n V h x).1 = (puncturedUnit p U n V) x.1 := rfl

/-- The whole logarithmic complex maps into the ordinary direct image on X. -/
def fullToPunctured : logarithmicComplex p U ⟶ puncturedComplex p U :=
  logarithmicInclusion p U ≫ (ambientPuncturedIso p U).hom

theorem fullToPunctured_mono (n : ℕ) : Mono ((fullToPunctured p U).f n) := by
  change Mono (((logarithmicInclusion p U).f n) ≫ ((ambientPuncturedIso p U).hom.f n))
  have := logarithmicInclusion_mono p U n
  infer_instance

theorem weightToLog_toPunctured (w : ℕ) :
    weightToLog p U w ≫ fullToPunctured p U = toPunctured p U w := by
  simp only [fullToPunctured, toPunctured, ← Category.assoc, weightToLog_inclusion]
end
end BinomialPowerSums.DivisorialLog
