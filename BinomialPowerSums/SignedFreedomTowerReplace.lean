import BinomialPowerSums.CompanionJetsRepresentatives

/-! # Coordinatewise recovery for families of arbitrary cardinality -/

namespace BinomialPowerSums.SignedFreedom.Tower
open CompanionJets
variable {ι : Type*}

/-- Coordinatewise recovery suffices also for infinite families. -/
theorem replace_each {K A : Type*} [Field K] [Field A] [Algebra K A]
    (f g : ι → A) (hf : AlgebraicIndependent K f)
    (hmem : ∀ (B : Subalgebra K A) i, g i ∈ B → f i ∈ B) :
    AlgebraicIndependent K g := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  let f' := fun i : t => f i.val
  let g' := fun i : t => g i.val
  have hf' : AlgebraicIndependent K f' :=
    hf.comp (fun i : t => i.val) Subtype.val_injective
  exact independent_of_mem_adjoin (y:=g') hf' (fun i =>
    hmem (Algebra.adjoin K (Set.range g')) i.val
      (Algebra.subset_adjoin (Set.mem_range_self (f:=g') i)))

end BinomialPowerSums.SignedFreedom.Tower
