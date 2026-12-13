import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Descent of differential subspaces to constant coordinates

A subspace of finitely supported coefficient vectors that is preserved
by coefficientwise differentiation is spanned by vectors with constant
coefficients. The argument first normalizes a nonzero vector of minimal
support, then eliminates one coordinate at a time.

This is the linear descent step for differential ideals in polynomial
rings whose indeterminates are constants. No existence or uniqueness
theorem for Picard–Vessiot extensions is assumed.
-/

namespace BinomialPowerSums.DifferentialConstants

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K I : Type*} [Field K] [Differential K]

/-- Differentiate every coefficient, leaving the support indices fixed. -/
def coefficientDerivative (v : I →₀ K) : I →₀ K :=
  v.mapRange Differential.deriv (map_zero _)

@[simp] theorem coefficientDerivative_apply (v : I →₀ K) (i : I) :
    coefficientDerivative v i = (v i)′ := rfl

theorem coefficientDerivative_support (v : I →₀ K) :
    (coefficientDerivative v).support ⊆ v.support :=
  Finsupp.support_mapRange

/-- A nonzero stable subspace supported on a finite set contains a
normalized horizontal vector supported on the same set. -/
theorem exists_horizontal_supported (W : Submodule K (I →₀ K))
    (hW : ∀ v ∈ W, coefficientDerivative v ∈ W)
    (v : I →₀ K) (hv : v ∈ W) (hne : v ≠ 0) :
    ∃ u : I →₀ K, ∃ i : I, u ∈ W ∧ coefficientDerivative u = 0 ∧
      u.support ⊆ v.support ∧ u i = 1 := by
  classical
  let P : ℕ → Prop := fun n => ∃ u : I →₀ K,
    u ∈ W ∧ u ≠ 0 ∧ u.support ⊆ v.support ∧ u.support.card = n
  have hex : ∃ n, P n := ⟨v.support.card,v,hv,hne,fun _ h => h,rfl⟩
  obtain ⟨u,hu,hun,hsu,hcu⟩ := Nat.find_spec hex
  have hmin (w : I →₀ K) (hw : w ∈ W) (hwn : w ≠ 0)
      (hws : w.support ⊆ v.support) : u.support.card ≤ w.support.card := by
    rw [hcu]
    exact Nat.find_min' hex ⟨w,hw,hwn,hws,rfl⟩
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hun
  have hui : u i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let q : I →₀ K := (u i)⁻¹ • u
  have hq : q ∈ W := W.smul_mem _ hu
  have hqi : q i = 1 := by
    change (u i)⁻¹*u i = 1
    exact inv_mul_cancel₀ hui
  have hqs : q.support ⊆ u.support := Finsupp.support_smul
  have hdi : coefficientDerivative q i = 0 := by
    rw [coefficientDerivative_apply,hqi,Derivation.map_one_eq_zero]
  have hds : (coefficientDerivative q).support ⊆ q.support.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_,coefficientDerivative_support q hj⟩
    intro he
    subst j
    exact Finsupp.mem_support_iff.mp hj hdi
  have hd : coefficientDerivative q = 0 := by
    by_contra hd
    have hsmall := hmin (coefficientDerivative q) (hW q hq) hd
      (hds.trans (Finset.erase_subset _ _) |>.trans hqs |>.trans hsu)
    have hiq : i ∈ q.support := Finsupp.mem_support_iff.mpr (by rw [hqi]; exact one_ne_zero)
    have hlt : (coefficientDerivative q).support.card < u.support.card :=
      lt_of_lt_of_le
        (lt_of_le_of_lt (Finset.card_le_card hds) (Finset.card_erase_lt_of_mem hiq))
        (Finset.card_le_card hqs)
    exact (not_lt_of_ge hsmall) hlt
  exact ⟨q,i,hq,hd,hqs.trans hsu,hqi⟩

/-- Every stable coefficient subspace is spanned by its horizontal vectors. -/
theorem eq_span_horizontal (W : Submodule K (I →₀ K))
    (hW : ∀ v ∈ W, coefficientDerivative v ∈ W) :
    W = Submodule.span K {v : I →₀ K | v ∈ W ∧ coefficientDerivative v = 0} := by
  classical
  let T := Submodule.span K {v : I →₀ K | v ∈ W ∧ coefficientDerivative v = 0}
  have hall : ∀ n : ℕ, ∀ v : I →₀ K, v ∈ W → v.support.card = n → v ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hn
      by_cases hz : v = 0
      · rw [hz]
        exact T.zero_mem
      obtain ⟨u,i,hu,hdu,hus,hui⟩ := exists_horizontal_supported W hW v hv hz
      let w : I →₀ K := v-(v i) • u
      have hw : w ∈ W := W.sub_mem hv (W.smul_mem _ hu)
      have hiu : i ∈ u.support := Finsupp.mem_support_iff.mpr (by rw [hui]; exact one_ne_zero)
      have hiv : i ∈ v.support := hus hiu
      have hws : w.support ⊆ v.support.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_,?_⟩
        · intro hji
          subst j
          apply Finsupp.mem_support_iff.mp hj
          simp only [w,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hui,mul_one,sub_self]
        · by_contra hjv
          have hvj : v j = 0 := not_ne_iff.mp (fun h => hjv (Finsupp.mem_support_iff.mpr h))
          have huj : u j = 0 := not_ne_iff.mp
            (fun h => hjv (hus (Finsupp.mem_support_iff.mpr h)))
          apply Finsupp.mem_support_iff.mp hj
          simp only [w,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hvj,huj,
            mul_zero,sub_self]
      have hlt : w.support.card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card hws) (Finset.card_erase_lt_of_mem hiv)
      have hwT : w ∈ T := ih w.support.card hlt w hw rfl
      have huT : u ∈ T := Submodule.subset_span ⟨hu,hdu⟩
      have hsum := T.add_mem hwT (T.smul_mem (v i) huT)
      simpa only [w,sub_add_cancel] using hsum
  apply le_antisymm
  · intro v hv
    exact hall v.support.card v hv rfl
  · exact Submodule.span_le.mpr fun _ h => h.1

end
end BinomialPowerSums.DifferentialConstants
