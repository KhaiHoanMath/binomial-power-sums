import BinomialPowerSums.ComparisonDescentCriterion
import BinomialPowerSums.ComparisonDescentEquivariant
import BinomialPowerSums.ComparisonDescentResolution

/-!
# Horizontal Mayer–Vietoris from operations on a common sheaf complex

It suffices to identify the scalar and derivative operations separately
on each open. The actual connecting map and its equivariance are supplied
by an injective resolution. No naturality of the chosen identifications
between different opens is needed.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open OpenHypercohomology

variable {T : TopCat.{0}} {F : CochainComplex.Plus (Sheaves ℚ T)}

abbrev Operator (F : CochainComplex.Plus (Sheaves ℚ T)) :=
  (localize ℚ T).obj F ⟶ (localize ℚ T).obj F

structure Corresponds (a : K → Operator F) (b : Operator F)
    (U : Opens T) (i : ℤ) {V : Type} [AddCommGroup V] [Module K V] (D : Connection K V) where
  e : V ≃+ group F U i
  scalar : ∀ r x, e (r • x) = (openH ℚ U i).map (a r) (e x)
  derivative : ∀ x, e (D.deriv x) = (openH ℚ U i).map b (e x)

private def liftMatch {J : CochainComplex.Plus (Sheaves ℚ T)}
    (e : ∀ U i, sectionH J U i ≅ group F U i)
    (l : Operator F → (J ⟶ J))
    (hl : ∀ b U i, onSections U i (l b) ≫ (e U i).hom =
      (e U i).hom ≫ (openH ℚ U i).map b)
    {a : K → Operator F} {b : Operator F}
    {U : Opens T} {i : ℤ} {V : Type} [AddCommGroup V] [Module K V] {D : Connection K V}
    (m : Corresponds a b U i D) : Matching (l ∘ a) (l b) U i D := by
  let g := (e U i).toLinearEquiv
  refine ⟨m.e.trans g.symm.toAddEquiv,?_,?_⟩
  · intro r x
    apply g.injective
    change g (g.symm (m.e (r • x))) = g (onSections U i (l (a r)) (g.symm (m.e x)))
    rw [g.apply_symm_apply,m.scalar]
    have he := ConcreteCategory.congr_hom (hl (a r) U i) (g.symm (m.e x))
    exact ((congrArg ((openH ℚ U i).map (a r)) (g.apply_symm_apply _).symm).trans he.symm)
  · intro x
    apply g.injective
    change g (g.symm (m.e (D.deriv x))) = g (onSections U i (l b) (g.symm (m.e x)))
    rw [g.apply_symm_apply,m.derivative]
    have he := ConcreteCategory.congr_hom (hl b U i) (g.symm (m.e x))
    exact ((congrArg ((openH ℚ U i).map b) (g.apply_symm_apply _).symm).trans he.symm)

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]

def CommonOperations : Prop :=
  ∃ (F : CochainComplex.Plus (Sheaves ℚ (TopCat.of X))) (a : K → Operator F)
    (b : Operator F), ∀ (Y : Scheme.{0}) (u : Y ⟶ X) [IsOpenImmersion u] (q : ℤ),
      Nonempty (Corresponds a b u.opensRange q (gaussManinConnection (u ≫ p) q))

variable {p}

theorem CommonOperations.segment (h : CommonOperations p) (d : ℕ) : HorizontalSegment p d := by
  obtain ⟨F,a,b,h⟩ := h
  obtain ⟨J,hJ,e,hl⟩ := simultaneous F
  choose l hl using hl
  intro C U Y w _ hw
  let S := C.j.opensRange ⊓ U
  have hs := h S S.ι d
  have ht := h Y w (d+1 : ℕ)
  have hr := h U U.ι (d+1 : ℕ)
  rw [Scheme.Opens.opensRange_ι] at hs hr
  rw [hw] at ht
  exact matching_exact hJ (by push_cast; rfl : (d:ℤ)+1 = ((d+1:ℕ):ℤ))
    (liftMatch e l hl hs.some) (liftMatch e l hl ht.some)
    (liftMatch e l hl (h _ C.j (d+1 : ℕ)).some) (liftMatch e l hl hr.some)

end
end BinomialPowerSums.AffineComparison
