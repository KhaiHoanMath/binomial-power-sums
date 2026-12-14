import BinomialPowerSums.MiddleConstituent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Finite filtrations by simple differential constituents

Every finite-dimensional connection is an iterated extension of its
simple horizontal subquotients. Consequently an assertion on all simple
constituents gives a finite extension statement for the entire connection.
The induction is on the actual vector-space dimension; it does not assume
semisimplicity or simplicity of the initial connection.
-/

namespace BinomialPowerSums.PeriodSubquotient

noncomputable section
universe u v

variable {K : Type u} [Field K] [Differential K]

private theorem finite_filtration_aux (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (D : Connection K V), Module.finrank K V = n →
      ∀ P : DifferentialProperty.{u,v} K,
        (∀ {W : Type v} [AddCommGroup W] [Module K W]
          (E : Connection K W), E.Simple → E.IsSubquotientOf D → P E) →
        IteratedExtension P D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ D hdim P hP
    classical
    by_cases hz : Subsingleton V
    · exact .zero D hz
    have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hz
    by_cases hs : D.Simple
    · exact .single D (hP D hs (.refl D))
    have hex : ∃ S : Submodule K V, D.Stable S ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
      by_contra! h
      apply hs
      refine ⟨inferInstance,fun S hS => ?_⟩
      by_cases hbot : S = ⊥
      · exact Or.inl hbot
      · exact Or.inr (h S hS hbot)
    obtain ⟨S,hS,hbot,htop⟩ := hex
    have hsub : Module.finrank K S < n := hdim ▸ Submodule.finrank_lt htop
    have hquot : Module.finrank K (V ⧸ S) < n := by
      have hpos : 0 < Module.finrank K S := by
        have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hbot
        exact Module.finrank_pos
      have hadd := S.finrank_quotient_add_finrank
      omega
    have hleft : IteratedExtension P (D.restrict S hS) := by
      apply ih _ hsub S (D.restrict S hS) rfl P
      intro W _ _ E hE hED
      exact hP E hE (hED.trans
        ⟨S,hS,LinearMap.id,fun _ => rfl,Function.surjective_id⟩)
    have hright : IteratedExtension P (D.quotient S hS) := by
      apply ih _ hquot (V ⧸ S) (D.quotient S hS) rfl P
      intro W _ _ E hE hED
      exact hP E hE (hED.trans (.of_surjective S.mkQ
        (D.horizontal_quotient S hS) S.mkQ_surjective))
    exact .step (D.restrict S hS) D (D.quotient S hS) S.subtype S.mkQ
      (D.horizontal_restrict S hS) (D.horizontal_quotient S hS)
      S.injective_subtype S.mkQ_surjective (by simp) hleft hright

/-- A finite-dimensional connection is a finite extension of any class
containing all its simple horizontal subquotients. -/
theorem Connection.iteratedExtension_of_simple_subquotients
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Connection K V) (P : DifferentialProperty.{u,v} K)
    (hP : ∀ {W : Type v} [AddCommGroup W] [Module K W]
      (E : Connection K W), E.Simple → E.IsSubquotientOf D → P E) :
    IteratedExtension P D :=
  finite_filtration_aux (Module.finrank K V) V D rfl P hP

/-- The simple constituents in the finite extension can be retained as
actual subquotients of the original connection. -/
theorem Connection.simple_constituent_filtration
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Connection K V) :
    IteratedExtension (fun {W : Type v} [AddCommGroup W] [Module K W]
      (E : Connection K W) => E.Simple ∧ E.IsSubquotientOf D) D := by
  apply D.iteratedExtension_of_simple_subquotients
  intro W _ _ E hE hED
  exact ⟨hE,hED⟩

end
end BinomialPowerSums.PeriodSubquotient
