import BinomialPowerSums.QuarticFifthRelativeMixedDerivativeField
import BinomialPowerSums.IndependentDerivativeBlocks
import BinomialPowerSums.FifthCompanionShiftedJets

/-!
# Exact successive degrees for the complete ordinary quartic/fifth collection

Every ordering of the five canonical rows has the prescribed increments:
four for each fifth-power companion, two for the quartic seed, and three
for the quartic positive companion. The proof uses the jointly independent
seventeen initial jets and the separate rational generation of every row.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev MixedRow := Fin 3 ⊕ Fin 2

def mixedRows : MixedRow → ℕ → L :=
  Sum.elim (fun j n => jet (ordinaryCompanion 5 j.val) n)
    (fun j n => jet (ordinaryCompanion 4 j.val) n)

def mixedRowLength : MixedRow → ℕ
  | .inl _ => 4
  | .inr j => Fin.cases 2 (fun _ => 3) j

private def mixedInitialIndex (z : Σ r, Fin (mixedRowLength r)) : MixedJetIndex := by
  rcases z with ⟨r,k⟩
  cases r with
  | inl j => exact .inl (j,k)
  | inr j =>
    cases j using Fin.cases with
    | zero => exact .inr (.inl k)
    | succ j => exact .inr (.inr k)

private def mixedInitialRow : MixedJetIndex → Σ r, Fin (mixedRowLength r)
  | .inl (j,k) => ⟨.inl j,k⟩
  | .inr (.inl k) => ⟨.inr 0,k⟩
  | .inr (.inr k) => ⟨.inr 1,k⟩

private theorem mixedInitialIndex_leftInverse :
    Function.LeftInverse mixedInitialRow mixedInitialIndex := by
  rintro ⟨r,k⟩
  cases r with
  | inl j => rfl
  | inr j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

private theorem mixedInitialIndex_value (z : Σ r, Fin (mixedRowLength r)) :
    mixedLaurentTuple (mixedInitialIndex z) = mixedRows z.1 z.2.val := by
  rcases z with ⟨r,k⟩
  cases r with
  | inl j => rfl
  | inr j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

theorem mixedInitialBlocks_independent :
    AlgebraicIndependent K (fun z : Σ r, Fin (mixedRowLength r) => mixedRows z.1 z.2.val) := by
  have h := seventeen_laurent_jets_independent.comp mixedInitialIndex
    mixedInitialIndex_leftInverse.injective
  convert h using 1
  funext z
  exact (mixedInitialIndex_value z).symm

theorem mixedRows_generate (r : MixedRow) (n : ℕ) :
    mixedRows r n ∈ IntermediateField.adjoin K
      (Set.range (fun i : Fin (mixedRowLength r) => mixedRows r i.val)) := by
  cases r with
  | inl j =>
    simpa only [mixedRows,mixedRowLength,Sum.elim_inl,Nat.zero_add] using
      FifthCompanionShifted.jet_mem_shifted (ordinaryCompanion 5 j.val)
        ((Label.ordinary 2).companion_mem j)
        (companion_not_eventually_zero (Label.ordinary 2) j) 0 n
  | inr j =>
    cases j using Fin.cases with
    | zero =>
      exact QuarticJet.initial_mem (Label.ordinary 1)
        (by simp [QuarticJet.triple]) (0 : Fin 2) n
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact QuarticJet.initial_mem (Label.ordinary 1)
        (by simp [QuarticJet.triple]) (1 : Fin 2) n

/-- Every ordering has exact successive degrees four, four, four, two,
and three for the indicated canonical rows. No injectivity assumption on
the ordering is required for these individual relative-degree equalities. -/
theorem mixed_derivative_increments (ord : MixedRow → ℕ) :
    Increments K mixedRows ord mixedRowLength :=
  increments_of_independent_initials mixedRows mixedRowLength
    mixedInitialBlocks_independent mixedRows_generate ord

end
end BinomialPowerSums.QuarticFifthAugmentedRelative
