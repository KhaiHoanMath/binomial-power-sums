import BinomialPowerSums.SignedFreedomRecurring

/-!
# Adjoining all first signed rows

The corrected rows use the velocities of their own exponents. These
velocities are still present after stage one precisely for the exponents
with a later terminal row. Each correction can therefore be removed
using a polynomial change of coordinates with one dependency.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries Companions Coincident HarmonicDigits SignedHarmonicDigits
  SignedPrescribed CompanionJets PrimeJet SharedPrime WeightedHalfPrimeBlocks Digits Tower
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ
variable {ι κ ν : Type*}

private theorem replace_with_reference (x : ι → L) (y z : ν → L) (q : ν → ι)
    (hi : AlgebraicIndependent E (Sum.elim x y))
    (hm : ∀ i, ∀ B : Subalgebra E L, z i ∈ B → x (q i) ∈ B → y i ∈ B) :
    AlgebraicIndependent E (Sum.elim x z) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let A : Set ν := Sum.inr ⁻¹' T
  have hA : A.Finite := hT.preimage Sum.inr_injective.injOn
  let U := T ∪ (Sum.inl ∘ q) '' A
  have hU : U.Finite := hT.union (hA.image _)
  let := hU.fintype
  have hu : AlgebraicIndependent E (fun i : U => Sum.elim x z i.val) := by
    have h := hi.comp (fun i : U => i.val) Subtype.val_injective
    apply independent_of_mem_adjoin h
    let B := Algebra.adjoin E (Set.range fun i : U => Sum.elim x z i.val)
    have hv (i) (h : i ∈ U) : Sum.elim x z i ∈ B :=
      Algebra.subset_adjoin (Set.mem_range_self (f:=fun i : U => Sum.elim x z i.val) ⟨i,h⟩)
    rintro ⟨i|i,h⟩
    · exact hv _ h
    · have ha : i ∈ A := by
        rcases h with h|⟨k,_,hk⟩
        · exact h
        · cases hk
      exact hm i B (hv _ h) (hv _ (Or.inr ⟨i,ha,rfl⟩))
  exact hu.comp (Set.inclusion (show T ⊆ U from Set.subset_union_left))
    (Set.inclusion_injective _)

theorem first_many (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (q : ν → ι) (hq : ∀ i,1 < j (q i))
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (s i)))
      (fun i => rationalLift (corrected (s (q i)))))) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (Tower.stage s j 1 i))
      (fun i => rationalLift (HalfBlocks.row (s (q i)) 1))) := by
  have h := start s j hs hj _ (fun i => corrected_fixed (hs (q i))) hi
  refine replace_with_reference _ _ _ q h ?_
  intro i B hz hx
  rw [Tower.stage,if_neg (hq i).not_ge] at hx
  exact correct_mem _ (hs _) B hz hx

/-- From the joint independence of the corrected rows and odd ratios,
recover all scheduled companions. The map `q` selects the additional
first rows and need not be finite. -/
theorem rows_of_corrected (e j : ι → ℕ)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (q : ν → ι) (hq : ∀ i,1 < j (q i))
    (a b : κ → ι) (k : κ → ℕ) (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i))
    (hki : Function.Injective k)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i-1)))
      (fun i => rationalLift (corrected (e (q i)-1))))) :
    AlgebraicIndependent E
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (Sum.elim (fun z : κ × Bool => series (alternatingCompanion
          (e (Tower.choose a b z)) (index k z)))
          (fun i => series (alternatingCompanion (e (q i)) 1)))) := by
  let s := fun i => e i - 1
  have hs (i) : 3 ≤ s i := by dsimp [s]; have := hj i; have := hw i; omega
  have heq (i) : s i + 1 = e i := by dsimp [s]; have := hj i; have := hw i; omega
  have lt (i l : ι) (h : e i < e l) : s i < s l := by
    rw [←heq,←heq] at h
    exact Nat.lt_of_succ_lt_succ h
  have hv (m : ℕ) (hm : 0 < m) (i : ν) :
      ∃ u,First (2*m-1) (HalfBlocks.row (s (q i)) 1) u := first_claim _ (hs _) m hm
  have h := pairs_of_start s j hs hj (fun i => by rw [heq]; exact hw i) a b k
    (fun i => lt _ _ (hab i)) hk ha hb hki _ hv (first_many s j hs hj q hq hi)
  have hrow (i m) : rationalLift (HalfBlocks.row (s i) m) =
      series (alternatingCompanion (e i) m) := by
    rw [HalfBlocks.row,heq,rationalLift_apply,lift_mk]
  simpa only [Tower.rows,hrow] using h

end
end BinomialPowerSums.SignedFreedom
