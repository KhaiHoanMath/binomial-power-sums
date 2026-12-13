import BinomialPowerSums.MiddleConstituent

/-! # Excluding a fixed simple constituent is a Serre property

This makes the exact-sequence criterion for simple constituents available
to the actual logarithmic weight filtration. In particular, a simple
subquotient of a finite family comes from one member of that family.
The statements include the empty family and require no finite-rank
assumption on the ambient connections.
-/

namespace BinomialPowerSums.PeriodSubquotient
noncomputable section

universe u v
variable {K : Type u} [Field K] [Differential K]
  {V : Type v} [AddCommGroup V] [Module K V] {G : Connection K V}

/-- A nonzero simple connection cannot be a subquotient of a zero module. -/
theorem Connection.Simple.not_subquotient_subsingleton (hG : G.Simple)
    {A : Type v} [AddCommGroup A] [Module K A]
    (D : Connection K A) (hz : Subsingleton A) : ¬ G.IsSubquotientOf D := by
  rintro ⟨S, _, f, _, hf⟩
  obtain ⟨x, y, hxy⟩ := hG.1.exists_pair_ne
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  exact hxy (congrArg f (Subtype.ext (hz.elim _ _)))

/-- The connections which do not contain a fixed simple constituent form
a Serre class. Exactness at the middle term suffices for extension closure. -/
theorem Connection.Simple.exclusion_serreClosed (hG : G.Simple) :
    SerreClosed (fun {A : Type v} [AddCommGroup A] [Module K A]
      (D : Connection K A) => ¬ G.IsSubquotientOf D) where
  zero D hz := hG.not_subquotient_subsingleton D hz
  equiv _ _ e he hD h := hD (h.trans (.of_surjective e.toLinearMap he e.surjective))
  sub _ S hS hD h :=
    hD (h.trans ⟨S, hS, LinearMap.id, fun _ => rfl, Function.surjective_id⟩)
  quot D S hS hD h :=
    hD (h.trans (.of_surjective S.mkQ (D.horizontal_quotient S hS) S.mkQ_surjective))
  ext := by
    intro A B C _ _ _ _ _ _ DA DB DC i q hi hq _ _ hex hA hC h
    exact (hG.of_exact h i q hi hq hex).elim hA hC

/-- Select an individual member of a finite family containing the given
simple constituent. -/
theorem Connection.Simple.of_family (hG : G.Simple)
    {ι : Type v} [Finite ι] {A : ι → Type v}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    (D : ∀ i, Connection K (A i))
    (h : G.IsSubquotientOf (Connection.family D)) :
    ∃ i, G.IsSubquotientOf (D i) := by
  by_contra! hn
  exact hG.exclusion_serreClosed.family D hn h

end
end BinomialPowerSums.PeriodSubquotient
