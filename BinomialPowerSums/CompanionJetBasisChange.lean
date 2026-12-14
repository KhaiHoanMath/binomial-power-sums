import BinomialPowerSums.HalfLengths

/-!
# Initial jets under rational changes of sequence germs

The existing bounded-jet spanning lemma in HalfLengths transfers
independence to every finite rectangular family of formal derivatives.
Finite changes to representatives contribute only rational functions.
No change-of-basis matrix is needed in the statement.
-/

namespace BinomialPowerSums.CompanionJets

open Set Filter
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- A finite independent rectangular jet family remains independent
under any same-sized rational spanning family of sequence germs. -/
theorem jets_independent_of_germ_span {ι : Type*} [Fintype ι]
    (u v : ι → ℕ → ℚ) (n : ℕ)
    (hi : AlgebraicIndependent K (fun p : ι × Fin n ↦ jet (u p.1) p.2.val))
    (hspan : ∀ i, (u i : SequenceGerm) ∈
      Submodule.span ℚ (range fun j ↦ (v j : SequenceGerm))) :
    AlgebraicIndependent K (fun p : ι × Fin n ↦ jet (v p.1) p.2.val) := by
  apply independent_of_mem_adjoin hi
  rintro ⟨i,k⟩
  apply jet_mem_of_germ_mem_span (hspan i) k.val
  intro j l hl
  exact Algebra.subset_adjoin ⟨(j,⟨l,hl.trans_lt k.isLt⟩),rfl⟩

end
end BinomialPowerSums.CompanionJets
