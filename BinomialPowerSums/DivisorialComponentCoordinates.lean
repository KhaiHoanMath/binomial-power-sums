import BinomialPowerSums.DivisorialOpenComponents
import BinomialPowerSums.DivisorialChartEquations

/-! # Étale charts labeled by the generic points of the boundary

The input is an étale system of coordinates near a chosen center, with
each reduced component through the center cut out by a distinct coordinate.
All the conditions on the affine equations follow from this local description.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Scheme.IdealSheafData
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false

/-- The component labeled by a point has the reduced structure on its closure. -/
abbrev reducedComponent (η : ι → X) (i : ι) : X.IdealSheafData :=
  vanishingIdeal (Closeds.closure {η i})

theorem mem_reducedComponent (η : ι → X) (i : ι) (W : X.Opens) (y : (W : Scheme)) :
    y ∈ ((reducedComponent η i).comap W.ι).support ↔ η i ⤳ W.ι y := by
  rw [support_comap, specializes_iff_mem_closure]
  change W.ι y ∈ ((reducedComponent η i).support : Set X) ↔ _
  rw [reducedComponent, coe_support_vanishingIdeal]
  rfl

/-- Promote étale component equations on an open subscheme to a chart on
the ambient scheme. The indexing retains every global component label. -/
def componentChartOfCoordinates (p : X ⟶ Spec (.of K)) (U : X.Opens) (η : ι → X)
    (hU : ∀ y : X, y ∈ U ↔ ∀ i, ¬ η i ⤳ y)
    (W : X.Opens) (V : (W : Scheme).affineOpens) (x : (W : Scheme)) (hx : x ∈ V.1)
    {n : ℕ} (v : Fin n → (SchemeForms.regularAlgebras (W.ι ≫ p)).obj (op V.1))
    (he : @Algebra.Etale _ _ _ _ (MvPolynomial.aeval (R := K) v).toRingHom.toAlgebra)
    (a : {i : ι // x ∈ ((reducedComponent η i).comap W.ι).support} ↪ Fin n)
    (eqn : ∀ i, ((reducedComponent η i.1).comap W.ι).ideal V = Ideal.span {v (a i)})
    (absent : ∀ i, x ∉ ((reducedComponent η i).comap W.ι).support →
      ((reducedComponent η i).comap W.ι).comap V.1.ι = ⊤) :
    ComponentChart p U (W.ι ''ᵁ V.1) (reducedComponent η) := by
  let D := fun i => (reducedComponent η i).comap W.ι
  let I := {i : ι // x ∈ (D i).support}
  letI : Fintype I := Fintype.ofInjective a a.injective
  let A := (SchemeForms.regularAlgebras (W.ι ≫ p)).obj (op V.1)
  let := (MvPolynomial.aeval (R := K) v).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) K) A := he
  have hr (i : I) : IsLeftRegular (v (a i)) := regular_of_etale_aeval v he (a i)
  have hopen (y : (W : Scheme)) : y ∈ W.ι ⁻¹ᵁ U ↔ ∀ i, y ∉ (D i).support := by
    change W.ι y ∈ U ↔ _
    simp only [D, hU, mem_reducedComponent]
  refine ComponentChart.ofOpen (W := W) (V := V.1)
    ⟨⟨V.2, n, I, v, a, ⟨inferInstanceAs (Algebra.FormallyEtale (MvPolynomial (Fin n) K) A),
      inferInstanceAs (Module.Flat (MvPolynomial (Fin n) K) A)⟩, ?_, hr, ?_⟩,
      ⟨Subtype.val, Subtype.val_injective⟩, eqn, ?_⟩
  · intro i
    have hp := prime_component_on_chart W.ι (Closeds.closure {η i.1})
      isIrreducible_singleton.closure V hx i.2
    change (((reducedComponent η i.1).comap W.ι).ideal V).IsPrime at hp
    rw [eqn i] at hp
    by_cases ht : Nontrivial A
    · exact Or.inl ((Ideal.span_singleton_prime (hr i).ne_zero).mp hp)
    · have := not_nontrivial_iff_subsingleton.mp ht
      exact Or.inr (isUnit_of_subsingleton _)
  · exact cut_of_component_equations D _ hopen V x (fun i => v (a i)) eqn absent
  · intro i hi
    exact ideal_top_of_absent (D i) V (absent i (fun h => hi ⟨⟨i, h⟩, rfl⟩))

end
end BinomialPowerSums.DivisorialLog
