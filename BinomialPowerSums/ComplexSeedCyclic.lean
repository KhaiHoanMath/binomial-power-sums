import BinomialPowerSums.MiddleConstituent

/-! # Cyclic vectors in a differential subspace

Multiplying a vector by a scalar cannot enlarge the span of its first
m derivatives. This permits a different denominator for each vector
when testing irreducibility over a rational function field.
-/

namespace BinomialPowerSums.ComplexSeed

open PeriodSubquotient
open scoped Differential
noncomputable section
variable {K V : Type*} [Field K] [Differential K] [AddCommGroup V] [Module K V]
  (D : Connection K V) {m : ℕ}

/-- Initial derivatives of an arbitrary vector, starting with the vector itself. -/
def initialSpan (v : V) (m : ℕ) : Submodule K V :=
  Submodule.span K (Set.range (fun i : Fin m => (D.deriv^[i.val]) v))

theorem scaled_mem (v : V) (a : K) (i : ℕ) (hi : i < m) :
    (D.deriv^[i]) (a • v) ∈ initialSpan D v m := by
  induction i generalizing m with
  | zero =>
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨0,hi⟩,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hx := ih (Nat.lt_succ_self i)
    unfold initialSpan at hx
    have hle : initialSpan D v (i+1) ≤ initialSpan D v m := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨j.val,by omega⟩,rfl⟩
    generalize (D.deriv^[i]) (a • v) = w at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [← Function.iterate_succ_apply' D.deriv j.val v]
      exact Submodule.subset_span ⟨⟨j.val+1,by omega⟩,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx ih =>
      rw [D.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hle hx)) (Submodule.smul_mem _ _ ih)

/-- Independence after scaling implies independence for the original vector. -/
theorem independent_of_scaled (v : V) (a : K)
    (h : LinearIndependent K (fun i : Fin m => (D.deriv^[i.val]) (a • v))) :
    LinearIndependent K (fun i : Fin m => (D.deriv^[i.val]) v) := by
  have hle : initialSpan D (a • v) m ≤ initialSpan D v m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact scaled_mem D v a _ j.isLt
  unfold initialSpan at hle
  let := Module.Finite.span_of_finite K (Set.finite_range (fun i : Fin m => (D.deriv^[i.val]) v))
  have hb := Submodule.finrank_mono hle
  rw [finrank_span_eq_card h] at hb
  exact linearIndependent_iff_card_le_finrank_span.mpr hb

/-- If every nonzero vector has m independent initial derivatives,
a stable m-dimensional subspace is simple. -/
theorem simple_of_cyclic {S : Submodule K V} (hs : D.Stable S)
    (hm : 0 < m) (hd : Module.finrank K S = m)
    (h : ∀ v ∈ S, v ≠ 0 →
      LinearIndependent K (fun i : Fin m => (D.deriv^[i.val]) v)) :
    (D.restrict S hs).Simple := by
  have hdim := hm.trans_eq hd.symm
  have := Module.finite_of_finrank_pos hdim
  refine ⟨Module.nontrivial_of_finrank_pos hdim, fun T ht => ?_⟩
  by_cases ht' : T = ⊤
  · exact Or.inr ht'
  left
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hn
  let A := D.restrict S hs
  have hy (n : ℕ) : (A.deriv^[n]) x ∈ T :=
    Set.MapsTo.iterate (s := (T : Set _)) (fun y h => ht y h) n hx
  let w (j : Fin m) : T := ⟨_,hy j.val⟩
  let π : T →ₗ[K] V := S.subtype.comp T.subtype
  have he (n : ℕ) : ((A.deriv^[n]) x).val = (D.deriv^[n]) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      rfl
  have hi : LinearIndependent K w := by
    apply LinearIndependent.of_comp π
    rw [show π ∘ w = (fun j : Fin m => (D.deriv^[j.val]) x.val) from funext fun j => he j.val]
    exact h x.val x.prop (fun hz => hn (Subtype.ext hz))
  have hb := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hb
  exact ((Submodule.finrank_lt ht').trans_eq hd).not_ge hb

end
end BinomialPowerSums.ComplexSeed
