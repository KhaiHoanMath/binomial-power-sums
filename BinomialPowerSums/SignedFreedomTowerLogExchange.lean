import BinomialPowerSums.CompanionJetsRepresentatives

/-! # Triangular replacement and finite restrictions at a fixed reference -/

namespace BinomialPowerSums.SignedFreedom.LogReference

open CompanionJets
variable {κ ν : Type*} {K A : Type*} [Field K] [Field A] [Algebra K A]

theorem exchange [Finite κ] [Finite ν] (x y : A) (f g : κ → A) (v : ν → A)
    (h : AlgebraicIndependent K (fun o : Option (Option κ ⊕ ν) =>
      o.elim y (Sum.elim (fun u : Option κ => u.elim x f) v)))
    (hm : ∀ (B : Subalgebra K A) i, x ∈ B → y ∈ B → g i ∈ B → f i ∈ B) :
    AlgebraicIndependent K (Sum.elim (fun o : Option κ => o.elim y g) v) := by
  let z := fun o : Option (Option κ ⊕ ν) => o.elim y (Sum.elim (fun u : Option κ => u.elim x g) v)
  have hz : AlgebraicIndependent K z := by
    apply independent_of_mem_adjoin h
    let B := Algebra.adjoin K (Set.range z)
    have hmem (o) : z o ∈ B := Algebra.subset_adjoin (Set.mem_range_self o)
    rintro (_|((_|i)|i))
    · exact hmem none
    · exact hmem (some (.inl none))
    · exact hm B i (hmem (some (.inl none))) (hmem none) (hmem (some (.inl (some i))))
    · exact hmem (some (.inr i))
  let a : Option κ ⊕ ν → Option (Option κ ⊕ ν)
    | .inl none => none
    | .inl (some i) => some (.inl (some i))
    | .inr i => some (.inr i)
  let b : Option (Option κ ⊕ ν) → Option κ ⊕ ν :=
    fun o => o.elim (.inl none) id
  have ha : Function.LeftInverse b a := by rintro ((_|i)|i) <;> rfl
  convert hz.comp a ha.injective using 1
  funext i
  rcases i with (_|i)|i <;> rfl

theorem extend (f : ℕ → A) (s : κ → ℕ)
    (hs : ∀ i,3 ≤ s i) (hsi : Function.Injective s) (v : ν → A)
    (hfin : ∀ (U : Set κ) [Fintype U] (t : U → ℕ), (∀ i,4 ≤ t i) → Function.Injective t →
      AlgebraicIndependent K (Sum.elim
        (fun o : Option U => o.elim (f 3) (fun i => f (t i))) v)) :
    AlgebraicIndependent K (Sum.elim (fun i => f (s i)) v) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let U : Set κ := {i | Sum.inl i ∈ T ∧ s i ≠ 3}
  have hU : U.Finite :=
    (hT.preimage Sum.inl_injective.injOn).subset (fun _ h => h.1)
  let := hU.fintype
  let t : U → ℕ := fun i => s i.val
  have ht (i : U) : 4 ≤ t i :=
    lt_of_le_of_ne (hs _) (Ne.symm i.property.2)
  have h := hfin U t ht (hsi.comp Subtype.val_injective)
  let a : T → Option U ⊕ ν
    | ⟨.inl i,hi⟩ => .inl (if he : s i = 3 then none else some ⟨i,hi,he⟩)
    | ⟨.inr i,_⟩ => .inr i
  let idx := fun o : Option U => o.elim 3 t
  have hindex (z : T) : Sum.map idx id (a z) = Sum.map s id z.val := by
    rcases z with ⟨i|i,_⟩
    · dsimp [a]
      split
      next h => simp [idx,h]
      next => rfl
    · rfl
  have ha : Function.Injective a := by
    intro x y hxy
    apply Subtype.ext
    apply (Sum.map_injective.mpr ⟨hsi,Function.injective_id⟩)
    rw [← hindex,← hindex,hxy]
  convert h.comp a ha using 1
  funext z
  rcases z with ⟨i|i,_⟩
  · dsimp [a]
    split
    next h => simp [h]
    next => rfl
  · rfl

end BinomialPowerSums.SignedFreedom.LogReference
