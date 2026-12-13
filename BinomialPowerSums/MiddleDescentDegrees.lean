import BinomialPowerSums.MiddleDescentMonodromy

/-! # Cohomological degree as an integer

A nonnegative complex has no negative hypercohomology. In particular
the degree-zero obstruction gives a lower bound even when realizations
are allowed in arbitrary integer degrees.
-/
namespace BinomialPowerSums.MiddleDescent
open CategoryTheory CategoryTheory.Limits DerivedOpenDirectImage VectorSheafScalars
open AlgebraicGeometry UniversalExterior ParameterCotangent RelativePeriodAlgebra
open PeriodSubquotient DifferentialBound
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The vanishing of negative hypercohomology requires no affineness
or acyclicity assumptions. -/
theorem negative_zero {k : Type u} [Field k] {T : TopCat.{u}}
    (C : CochainComplex (Sh k T) ℕ) {q : ℤ} (hq : q < 0) :
    IsZero (DivisorialLog.hypercohomology C q) := by
  let F := (extendNonnegative (Sh k T)).obj C
  have : F.obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (C.extend ComplexShape.embeddingUpNat) 0)
  obtain ⟨I,hI,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective F 0
  let J := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have : J.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have h (n : ℤ) : Injective (J.obj.X n) := (I.obj.X n).property
  have hJ := comparison_isIso k T q J
  have hd : IsIso ((derived k T q).map i) := derived_inverts k T q i hi
  have hn : IsZero ((VectorSheafScalars.ordinary k T q).obj J) :=
    CochainComplex.isZero_of_isGE (sectionsZ J) 0 q hq
  exact IsZero.of_iso hn ((asIso ((derived k T q).map i)) ≪≫
    (asIso ((comparison k T q).app J)).symm)

local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]

private theorem negative_subquotient {q : ℤ} (hq : q < 0) :
    (gaussManinConnection p q).IsSubquotientOf (gaussManinConnection p 0) := by
  have := ModuleCat.subsingleton_of_isZero (negative_zero (sheafDeRhamComplex p) hq)
  exact ⟨⊤, fun _ _ => Submodule.mem_top, 0, fun _ => Subsingleton.elim _ _,
    fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

theorem positive_integer_degree [QuasiCompact p] {r : ℕ} (hr : 3 ≤ r)
    {u : ℕ → ℚ} (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) {q : ℤ}
    (h : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p q)) : 1 ≤ q := by
  by_contra! hn
  apply higher_seeds_exclude_degree_zero p hr hu hμ hM hl
  rcases lt_or_eq_of_le (show q ≤ 0 by omega) with hq | rfl
  · exact h.trans (negative_subquotient p hq)
  · exact h

end
end BinomialPowerSums.MiddleDescent
