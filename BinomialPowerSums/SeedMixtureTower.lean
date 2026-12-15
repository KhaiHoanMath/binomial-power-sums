import BinomialPowerSums.SeedMixtureInitial

/-!
# Initial derivatives in a finite tower of cyclic spaces

In any ordering of a finite family, take from each row as many
initial derivatives as the increase in the joint rank at that step.
These vectors form a basis of the full differential span. Steps of
length zero include repeated rows.
-/

namespace BinomialPowerSums.SeedMixture.LinearTower

open PeriodSubquotient ComplexSeed
open scoped Differential
noncomputable section

variable {F V ι : Type*} [Field F] [Differential F] [AddCommGroup V] [Module F V]
  (D : Connection F V) (x : ι → V)

def rows (s : Set ι) : Submodule F V := ⨆ i ∈ s, D.cyclic (x i)

theorem le_rows {s : Set ι} {i : ι} (hi : i ∈ s) : D.cyclic (x i) ≤ rows D x s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem rows_le {s : Set ι} {S : Submodule F V} (h : ∀ i ∈ s, D.cyclic (x i) ≤ S) :
    rows D x s ≤ S := iSup_le fun i => iSup_le (h i)

theorem through (ord : ι → ℕ) (hi : Function.Injective ord) (i : ι) :
    rows D x {j | ord j ≤ ord i} = rows D x {j | ord j < ord i} ⊔ D.cyclic (x i) := by
  apply le_antisymm
  · apply rows_le
    intro j hj
    rcases (show ord j ≤ ord i from hj).lt_or_eq with h|h
    · exact (le_rows D x (s := {j | ord j < ord i}) h).trans le_sup_left
    · rw [hi h]
      exact le_sup_right
  · exact sup_le (rows_le D x (fun j hj => le_rows D x (Nat.le_of_lt hj))) (le_rows D x (show ord i ≤ ord i from le_rfl))

def initial (s : ι → ℕ) (p : Σ i, Fin (s i)) : V := (D.deriv^[p.2.val]) (x p.1)

variable (r : Set ι → ℕ) (ord : ι → ℕ)

def length (i : ι) : ℕ := r {j | ord j ≤ ord i} - r {j | ord j < ord i}

variable (hfin : ∀ s, Module.Finite F (rows D x s))
  (hs : ∀ s, D.Stable (rows D x s))
  (hr : ∀ s, Module.finrank F (rows D x s) = r s) (hi : Function.Injective ord)

include hfin hs hr hi in
theorem spans :
    Submodule.span F (Set.range (initial D x (length r ord))) = rows D x Set.univ := by
  let A := Submodule.span F (Set.range (initial D x (length r ord)))
  have aux (i : ι) : D.cyclic (x i) ≤ A := by
    induction h : ord i using Nat.strong_induction_on generalizing i with
    | h n ih =>
      let S := rows D x {j | ord j < ord i}
      have hS : S ≤ A := rows_le D x fun j hj =>
        ih (ord j) (by rw [← h]; exact hj) j rfl
      have ht := through D x ord hi i
      have : Module.Finite F ↥(S ⊔ D.cyclic (x i) : Submodule F V) := by
        unfold S
        rw [← ht]
        exact hfin _
      have he : Module.finrank F ↥(S ⊔ D.cyclic (x i) : Submodule F V) -
          Module.finrank F S = length r ord i := by
        unfold S
        rw [← ht,hr,hr]
        rfl
      have hw := step_span D S (hs _) (x i)
      rw [he] at hw
      refine le_sup_right.trans (hw.le.trans (sup_le hS ?_))
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨i,j⟩,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact le_rows D x (Set.mem_univ i) (Submodule.subset_span ⟨j.val,rfl⟩)
  · exact rows_le D x fun i _ => aux i

include hfin hr hi in
theorem sum_lengths [Fintype ι] : (∑ i, length r ord i) = r Set.univ := by
  have h0 : r ∅ = 0 := by
    have he : rows D x ∅ = ⊥ := eq_bot_iff.mpr (rows_le D x (fun i h => (Set.notMem_empty i h).elim))
    rw [← hr,he,finrank_bot]
  have hm : Monotone r := by
    intro s t h
    rw [← hr,← hr]
    have := hfin t
    exact Submodule.finrank_mono (rows_le D x (fun i hi => le_rows D x (h hi)))
  exact prefix_telescope r h0 hm ord hi

include hfin hs hr hi in
theorem independent [Fintype ι] :
    LinearIndependent F (initial D x (length r ord)) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Set.finrank,spans D x r ord hfin hs hr hi,hr,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (sum_lengths D x r ord hfin hr hi).le

end
end BinomialPowerSums.SeedMixture.LinearTower
