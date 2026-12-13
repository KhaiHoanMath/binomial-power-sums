import BinomialPowerSums.PrimeJetCubicPair

/-! # Arbitrary representatives for the six cubic jets

The two derivatives selected in each cubic row are the same for every
row, of orders zero and one. A change of rational solution basis changes
these entries by an invertible linear transformation and rational terms.
-/

namespace BinomialPowerSums.PrimeJet.CubicPair

open CompanionJets
open scoped LaurentSeries RatFunc
noncomputable section

private theorem pair_depth (i : CompanionIndex labels) : jetLength i = 2 := by
  obtain ⟨⟨f,hf⟩,j⟩ := i
  rcases show f = Label.ordinary 0 ∨ f = Label.alternating 0 from hf with rfl | rfl
  · suffices ∀ z : Fin (Label.ordinary 0).width, (Label.ordinary 0).depth z = 2 from this j
    intro z
    change Fin 2 at z
    fin_cases z <;> rfl
  · suffices ∀ z : Fin (Label.alternating 0).width, (Label.alternating 0).depth z = 2 from this j
    intro z
    change Fin 1 at z
    fin_cases z
    rfl

attribute [local instance 2000] Ring.toIntAlgebra

/-- Differentiating the change of representative for generating series
preserves rationality of the coefficients. -/
private theorem first_two_of_span {m : ℕ} {u : ℕ → ℚ} {v : Fin m → ℕ → ℚ}
    (h : (u : SequenceGerm) ∈ Submodule.span ℚ (Set.range fun i ↦ (v i : SequenceGerm)))
    (A : Subalgebra (RatFunc ℂ) (LaurentSeries ℂ))
    (hv : ∀ i, jet (v i) 0 ∈ A ∧ jet (v i) 1 ∈ A) :
    jet u 0 ∈ A ∧ jet u 1 ∈ A := by
  let B := Algebra.adjoin (RatFunc ℂ) (Set.range fun i ↦ series (v i))
  have hb : series u ∈ B := series_mem_of_germ_mem_span h B
    (fun i ↦ Algebra.subset_adjoin (Set.mem_range_self i))
  have hs : ∀ z ∈ B, z ∈ A ∧ laurentD z ∈ A := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      change jet (v i) 0 ∈ A ∧ laurentD (jet (v i) 0) ∈ A
      rw [laurentD_jet]
      exact hv i
    | algebraMap b =>
      obtain ⟨c,hc⟩ := stable_ratfunc b
      rw [hc]
      exact ⟨A.algebraMap_mem b,A.algebraMap_mem c⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact ⟨A.add_mem hx.1 hy.1,A.add_mem hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨A.mul_mem hx.1 hy.1,A.add_mem (A.mul_mem hx.1 hy.2) (A.mul_mem hy.1 hx.2)⟩
  rw [← laurentD_jet u 0]
  exact hs _ hb

/-- The six entries remain independent after an arbitrary rational change of
solution basis in each cubic family and independent finite changes of their
representatives. -/
theorem arbitrary_bases
    (B : ∀ f : labels, Module.Basis (Fin f.val.width) ℚ f.val.solutions)
    (U : ∀ f : labels, Fin f.val.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun z : JetIndex labels ↦ jet (U z.1.1 z.1.2) z.2.val) := by
  have ht : labels.Finite := (Set.finite_singleton _).insert _
  let := ht.fintype
  have hi := transcendence_basis.1.map' (f := (jetField labels).val) (jetField labels).val.injective
  apply independent_of_mem_adjoin hi
  let A := Algebra.adjoin (RatFunc ℂ)
    (Set.range fun z : JetIndex labels ↦ jet (U z.1.1 z.1.2) z.2.val)
  rintro ⟨⟨f,j⟩,k⟩
  have hspan : (f.val.companion j : SequenceGerm) ∈
      Submodule.span ℚ (Set.range fun i ↦ (U f i : SequenceGerm)) := by
    let x : f.val.solutions := ⟨_,f.val.companion_mem j⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨(B f).repr x, ?_⟩
    have he := congrArg f.val.solutions.subtype ((B f).sum_repr x)
    rw [map_sum] at he
    simpa only [hU, map_smul, Submodule.subtype_apply] using he
  have hv (i : Fin f.val.width) (d : ℕ) (hd : d < 2) : jet (U f i) d ∈ A := by
    have hi : d < jetLength (t := labels) ⟨f,i⟩ := by rw [pair_depth]; exact hd
    exact Algebra.subset_adjoin ⟨⟨⟨f,i⟩,⟨d,hi⟩⟩,rfl⟩
  have h := first_two_of_span hspan A (fun i ↦ ⟨hv i 0 (by decide),hv i 1 (by decide)⟩)
  have hk : k.val < 2 := lt_of_lt_of_eq k.isLt (pair_depth _)
  change jet (f.val.companion j) k.val ∈ A
  rcases show k.val = 0 ∨ k.val = 1 by omega with h0 | h1
  · rw [h0]
    exact h.1
  · rw [h1]
    exact h.2

open AperySpace FactorCriterion

/-- For every pair of minimal recurrences the chosen rational representatives
and their first derivatives are jointly algebraically independent. -/
theorem minimal_recurrences
    (Q : ∀ f : labels, Fin (f.val.width+1) → RatFunc ℂ)
    (hl : ∀ f, Q f (Fin.last _) ≠ 0) (hf : ∀ f, Ann (Q f) f.val.source)
    (B : ∀ f : labels, Module.Basis (Fin f.val.width) ℚ (rationalSolutions (Q f)))
    (U : ∀ f : labels, Fin f.val.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun z : JetIndex labels ↦ jet (U z.1.1 z.1.2) z.2.val) := by
  have transfer (A : labels → Submodule ℚ SequenceGerm)
      (hA : A = fun f ↦ f.val.solutions)
      (C : ∀ f : labels, Module.Basis (Fin f.val.width) ℚ (A f))
      (hC : ∀ f i, (U f i : SequenceGerm) = (C f i).val) :
      AlgebraicIndependent (RatFunc ℂ)
        (fun z : JetIndex labels ↦ jet (U z.1.1 z.1.2) z.2.val) := by
    subst A
    exact arbitrary_bases C U hC
  exact transfer (fun f ↦ rationalSolutions (Q f))
    (funext fun f ↦ f.val.solution_space _ (hl f) (hf f)) B hU

end
end BinomialPowerSums.PrimeJet.CubicPair
