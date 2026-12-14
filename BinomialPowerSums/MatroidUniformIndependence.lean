module
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Push

/-! # Uniform finite independence survives finite contraction

Uniform independence for sufficiently large tuples of each finite size
persists after contracting a fixed finite set. Auxiliary choices remain
uniform. A single contraction cannot make two disjoint parts of an
independent set both dependent.
-/

@[expose] public section
namespace BinomialPowerSums.MatroidUniform
open Set
open scoped Matroid
noncomputable section
set_option maxHeartbeats 600000

variable {E : Type*}

/-- Every sufficiently large distinct parameter tuple is independent,
uniformly over all admissible auxiliary choices. -/
def UniformIndependent (M : Matroid E) (f : ℕ → ℕ → E)
    (P : ℕ → ℕ → Prop) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ e : Fin n → ℕ,
    Function.Injective e → (∀ i,N ≤ e i) →
    ∀ j : Fin n → ℕ, (∀ i,P (e i) (j i)) →
      M.Indep (Set.range (fun i ↦ f (e i) (j i))) ∧
        Function.Injective (fun i ↦ f (e i) (j i))

/-- Contracting one element can make at most one of two disjoint
independent blocks internally dependent. -/
theorem contract_one_block (M : Matroid E) (a : E) {I J : Set E}
    (h : M.Indep (I ∪ J)) (hd : Disjoint I J) :
    (M ／ {a}).Indep I ∨ (M ／ {a}).Indep J := by
  have hI := h.subset Set.subset_union_left
  have hJ := h.subset Set.subset_union_right
  by_cases ha : M.IsNonloop a
  · by_contra hn
    have hn := not_or.mp hn
    have hcl (X : Set E) (hX : M.Indep X)
        (hnX : ¬(M ／ {a}).Indep X) : a ∈ M.closure X := by
      by_contra hncl
      obtain ⟨hi,hm⟩ := hX.notMem_closure_iff ha.mem_ground |>.mp hncl
      exact hnX (ha.contractElem_indep_iff.mpr ⟨hm,hi⟩)
    have hmem : a ∈ M.closure (I ∩ J) := by
      rw [h.closure_inter_eq_inter_closure]
      exact ⟨hcl I hI hn.1,hcl J hJ hn.2⟩
    rw [hd.inter_eq,Matroid.closure_empty] at hmem
    exact ha.not_isLoop hmem
  · by_cases hag : a ∈ M.E
    · have hl : M.IsLoop a := Matroid.isLoop_of_not_isNonloop hag ha
      have he : M ／ {a} = M ＼ {a} :=
        Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hl)
      rw [he]
      exact Or.inl (Matroid.delete_indep_iff.mpr
        ⟨hI,Set.disjoint_singleton_right.mpr (hl.notMem_of_indep hI)⟩)
    · rw [Matroid.contractElem_eq_self hag]
      exact Or.inl hI

/-- Uniform finite independence persists after one contraction. -/
theorem UniformIndependent.contractElem {M : Matroid E}
    {f : ℕ → ℕ → E} {P : ℕ → ℕ → Prop}
    (h : UniformIndependent M f P) (a : E) :
    UniformIndependent (M ／ {a}) f P := by
  classical
  intro n
  obtain ⟨N,hN⟩ := h (n+n)
  by_contra hn
  simp only [not_exists,not_forall] at hn
  obtain ⟨e₁,he₁,hN₁,j₁,hP₁,hbad₁⟩ := hn N
  obtain ⟨e₂,he₂,hN₂,j₂,hP₂,hbad₂⟩ := hn (max N (Finset.univ.sup e₁+1))
  have hsep (i k : Fin n) : e₁ i < e₂ k := by
    have hi := Finset.le_sup (f:=e₁) (Finset.mem_univ i)
    have hk := (le_max_right N (Finset.univ.sup e₁+1)).trans (hN₂ k)
    omega
  let e : Fin n ⊕ Fin n → ℕ := Sum.elim e₁ e₂
  let j : Fin n ⊕ Fin n → ℕ := Sum.elim j₁ j₂
  have he : Function.Injective e := by
    rintro (i|i) (k|k) hik
    · exact congrArg Sum.inl (he₁ hik)
    · exact False.elim ((hsep i k).ne hik)
    · exact False.elim ((hsep k i).ne hik.symm)
    · exact congrArg Sum.inr (he₂ hik)
  have hlarge (z : Fin n ⊕ Fin n) : N ≤ e z := by
    cases z with
    | inl i => exact hN₁ i
    | inr i => exact (le_max_left _ _).trans (hN₂ i)
  have hP (z : Fin n ⊕ Fin n) : P (e z) (j z) := by
    cases z with
    | inl i => exact hP₁ i
    | inr i => exact hP₂ i
  let q : Fin (n+n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  have hfin := hN (e ∘ q) (he.comp q.injective)
    (fun i ↦ hlarge (q i)) (j ∘ q) (fun i ↦ hP (q i))
  let x₁ : Fin n → E := fun i ↦ f (e₁ i) (j₁ i)
  let x₂ : Fin n → E := fun i ↦ f (e₂ i) (j₂ i)
  let x : Fin n ⊕ Fin n → E := fun z ↦ f (e z) (j z)
  have hxelim : x = Sum.elim x₁ x₂ := by
    funext z
    cases z <;> rfl
  have hrange : Set.range (fun i : Fin (n+n) ↦ f (e (q i)) (j (q i))) =
      Set.range x := by
    change Set.range (x ∘ q) = Set.range x
    exact q.surjective.range_comp x
  have hx : M.Indep (Set.range x) := by
    rw [← hrange]
    exact hfin.1
  have hxi : Function.Injective x := by
    intro i k hik
    have heq : q.symm i = q.symm k := hfin.2 (by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hik)
    exact q.symm.injective heq
  have hd : Disjoint (Set.range x₁) (Set.range x₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨k,hk⟩
    have heq := hxi (show x (Sum.inl i) = x (Sum.inr k) from hk.symm)
    cases heq
  have hxunion : M.Indep (Set.range x₁ ∪ Set.range x₂) := by
    simpa only [hxelim,Set.Sum.elim_range] using hx
  rcases contract_one_block M a hxunion hd with hgood | hgood
  · exact hbad₁ ⟨hgood,hxi.comp Sum.inl_injective⟩
  · exact hbad₂ ⟨hgood,hxi.comp Sum.inr_injective⟩

/-- A finite contracted set changes the cutoff but preserves uniformity
over every parameter tuple and auxiliary choice. -/
theorem UniformIndependent.contractFinite {M : Matroid E}
    {f : ℕ → ℕ → E} {P : ℕ → ℕ → Prop}
    (h : UniformIndependent M f P) (S : Set E) (hS : S.Finite) :
    UniformIndependent (M ／ S) f P := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa only [Matroid.contract_empty] using h
  | @insert a S ha hS ih =>
    simpa only [Matroid.contract_contract,Set.union_singleton] using ih.contractElem a

end
end BinomialPowerSums.MatroidUniform
