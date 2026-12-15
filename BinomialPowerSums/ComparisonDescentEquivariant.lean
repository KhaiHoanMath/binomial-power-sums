import BinomialPowerSums.ComparisonDescentSegments
import BinomialPowerSums.ComparisonDescentNaturality

/-!
# From equivariant cohomology identifications to horizontal exactness

Only the identifications of the individual groups are required.
No compatibility between the four identifications is assumed.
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

open OpenHypercohomology HomologicalComplex

variable {T : TopCat.{0}} {F : CochainComplex.Plus (Sheaves ℚ T)}
    {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U U' : Opens T} {i j : ℤ} {a : K → (F ⟶ F)} {b : F ⟶ F}

/-- Matching the scalar action and the parameter derivative on a single
cohomology group, computed by sections of a common complex. -/
structure Matching (a : K → (F ⟶ F)) (b : F ⟶ F)
    (U : Opens T) (i : ℤ) (D : Connection K V) where
  e : V ≃+ sectionH F U i
  scalar : ∀ r x, e (r • x) = onSections U i (a r) (e x)
  derivative : ∀ x, e (D.deriv x) = onSections U i b (e x)

variable {D : Connection K V} {E : Connection K W}

theorem Matching.lift (s : Matching a b U i D) (t : Matching a b U' j E)
    (f : sectionH F U i ⟶ sectionH F U' j)
    (hf : ∀ c : F ⟶ F, f ≫ onSections U' j c = onSections U i c ≫ f) :
    ∃ g : V →ₗ[K] W, D.Horizontal E g ∧ ∀ x, t.e (g x) = f (s.e x) := by
  let g := t.e.symm.toAddMonoidHom.comp (f.hom.toAddMonoidHom.comp s.e.toAddMonoidHom)
  have he (x : V) : t.e (g x) = f (s.e x) := t.e.apply_symm_apply _
  have hs (r : K) (x : V) : g (r • x) = r • g x := by
    apply t.e.injective
    rw [he,s.scalar,t.scalar,he]
    exact (ConcreteCategory.congr_hom (hf (a r)) (s.e x)).symm
  let l : V →ₗ[K] W := { g with map_smul' := hs }
  refine ⟨l,fun x => t.e.injective ?_,he⟩
  change t.e (g (D.deriv x)) = t.e (E.deriv (g x))
  rw [he,s.derivative,t.derivative,he]
  exact (ConcreteCategory.congr_hom (hf b) (s.e x)).symm

theorem Matching.restrict (s : Matching a b U i D) (t : Matching a b U' i E)
    (h : U' ≤ U) :
    ∃ g : V →ₗ[K] W, D.Horizontal E g ∧
      ∀ x, t.e (g x) = homologyMap (resC F (homOfLE h)) i (s.e x) := by
  apply s.lift t
  intro c
  unfold onSections
  rw [← homologyMap_comp,← homologyMap_comp,sectionAction_res]

variable {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  {P : Connection K A} {Q : Connection K B}

theorem matching_exact (hF : ∀ n, Injective (F.obj.X n)) (hij : i+1=j)
    (s : Matching a b (U ⊓ U') i D) (t : Matching a b (U ⊔ U') j E)
    (l : Matching a b U j P) (r : Matching a b U' j Q) :
    ∃ (δ : V →ₗ[K] W) (g : W →ₗ[K] A × B),
      D.Horizontal E δ ∧ E.Horizontal (P.prod Q) g ∧ LinearMap.range δ = LinearMap.ker g := by
  obtain ⟨δ,hδ,h₁⟩ := s.lift t (connecting U U' hF i j hij)
    (connecting_natural U U' hF i j hij)
  obtain ⟨f,hf,h₂⟩ := t.restrict l le_sup_left
  obtain ⟨g,hg,h₃⟩ := t.restrict r le_sup_right
  refine ⟨δ,f.prod g,hδ,fun x => Prod.ext (hf x) (hg x),?_⟩
  ext x
  have he := connecting_range U U' hF i j hij (t.e x)
  rw [← h₂,← h₃,map_eq_zero_iff _ l.e.injective,map_eq_zero_iff _ r.e.injective] at he
  rw [LinearMap.mem_ker,LinearMap.prod_apply,Prod.mk_eq_zero]
  change x ∈ LinearMap.range δ ↔ f x = 0 ∧ g x = 0
  rw [← he]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨s.e y,(h₁ y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := s.e.surjective y
    exact ⟨z,t.e.injective ((h₁ z).trans hy)⟩

end
end BinomialPowerSums.AffineComparison
