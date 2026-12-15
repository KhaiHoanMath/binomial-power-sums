import BinomialPowerSums.GradedPrimeFlow
import BinomialPowerSums.OrdinaryCompleteRows
import BinomialPowerSums.CompleteMixedSpeedRank
import BinomialPowerSums.CompanionBlocksStage

/-!
# A finite linear test for arbitrary ordinary rectangles

Use all first companions at the indicated exponents. At each exponent
also take one common index j > 1. The odd prime operation in weight
2j-1 replaces the differences of harmonic rows by the corresponding
relative companions. The even operation restores the common reference.
The linear test is independent of j.
-/

namespace BinomialPowerSums.CompleteMixed

open Coincident DigitTangent HarmonicDigits PrimeJet SharedPrime HigherIndex
  CompanionBlocks Companions CompanionJets WeightedPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local notation "E" => field seeds
variable {ι : Type*} [Finite ι]

def ordinaryPair (e : Option ι → ℕ) (j : ℕ) (z : Option ι × Bool) : L :=
  series (ordinaryCompanion (e z.1) (if z.2 then j else 1))

private def gaps (e : Option ι → ℕ) (i : ι) := velocity (e none) (e (some i))

private def firstRows (e : Option ι → ℕ) (i : Option ι) := U (e i-1) 1

private theorem gaps_and_first (e : Option ι → ℕ) (hr : ∀ i, 3 ≤ e i)
    (he : Function.Injective e) (h : LinearIndependent ℚ (velocities₁ e)) :
    AlgebraicIndependent E (Sum.elim (fun i ↦ rationalLift (gaps e i))
      (fun i ↦ rationalLift (firstRows e i))) := by
  classical
  let _ := Fintype.ofFinite ι
  let family := fun z : Option ι × Bool ↦ if z.2 then rationalLift (firstRows e z.1) else
    rationalLift (z.1.elim (normalized (e none)) (gaps e))
  have hi : AlgebraicIndependent E family := by
    apply independent_of_mem_adjoin (first_coordinates e hr he h)
    let A := Algebra.adjoin E (Set.range family)
    have hm (z) : family z ∈ A := Algebra.subset_adjoin (Set.mem_range_self z)
    have hp : rationalLift (normalized (e none)) ∈ A := hm (none,false)
    rintro ⟨i,_|_⟩
    · cases i with
      | none => exact hp
      | some i =>
        have h' : rationalLift (gaps e i) ∈ A := hm (some i,false)
        rw [gaps,velocity,map_sub] at h'
        exact sub_add_cancel (rationalLift (normalized (e (some i))))
          (rationalLift (normalized (e none))) ▸ A.add_mem h' hp
    · have h' : rationalLift (firstRows e i) ∈ A := hm (i,true)
      let r : Exponent := ⟨e i,hr i⟩
      have hd : rationalLift (seed (e i)) ≠ 0 := by
        have h1 := congrArg rationalLift (seed_inverse (e i))
        rw [map_mul,map_one] at h1
        exact left_ne_zero_of_mul_eq_one h1
      have hc := A.algebraMap_mem
        (⟨_,inv_mem (lift_seed_mem r)⟩ : E)
      change rationalLift (ratio (e i) 1) ∈ A
      have hsr : rationalLift (seed (e i)) * rationalLift (ratio (e i) 1) =
          series (ordinaryCompanion (e i) 1) := seed_ratio_row r _
      rw [← inv_mul_cancel_left₀ hd (rationalLift _),hsr]
      rw [firstRows,U,rationalLift_apply,lift_mk,
        Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ e i)] at h'
      exact A.mul_mem hc h'
  let f : ι ⊕ Option ι → Option ι × Bool := Sum.elim (fun i ↦ (some i,false)) (fun i ↦ (i,true))
  have hf : Function.Injective f := by rintro (i|i) (j|j) h' <;> simp [f] at h' ⊢ <;> assumption
  convert hi.comp f hf using 1
  funext z
  cases z <;> rfl

private def stepRows (e : Option ι → ℕ) (j : ℕ) : ι ⊕ Option ι → ℚ⟦X⟧ :=
  Sum.elim (fun i ↦ relative j (e none) (e (some i))) (firstRows e)

private theorem restore (e : Option ι → ℕ) (hr : ∀ i, 3 ≤ e i)
    (he : Function.Injective e) (h : LinearIndependent ℚ (velocities₁ e))
    (j : ℕ) (hj : 2 ≤ j) :
    AlgebraicIndependent E (fun i : Option (ι ⊕ Option ι) ↦
      rationalLift (i.elim (U (e none-1) j) (stepRows e j))) := by
  let t := 2*j-1
  have h0 : 0 < t := by omega
  have hx (i : ι) : First t (relative j (e none) (e (some i))) (gaps e i) :=
    relative_first j _ _ (by omega) (hr _) (hr _)
  have hy (i) : First t (gaps e i) 0 :=
    (velocity_first _ _ (hr none) (hr (some i))).raise (by omega)
  have hv (i) : First t (firstRows e i) 0 := row_invariant (by decide) (by omega)
  have hodd := GradedPrimeFlow.replace (operation t h0) (operation_silent _ h0)
    _ _ _ hx hy hv (gaps_and_first e hr he h)
  have hz : AlgebraicIndependent E (fun i ↦ rationalLift (stepRows e j i)) := by
    convert hodd using 1
    funext z
    cases z <;> rfl
  have hi (z) : First (2*j) (stepRows e j z) 0 := by
    rcases z with i|i
    · exact (hx i).raise (by omega)
    · exact (hv i).raise (by omega)
  exact GradedPrimeFlow.constant_replace (operation (2*j) (by omega)) (operation_silent _ (by omega))
    (U (e none-1) j) (PowerSeries.C (amplitude (e none-1) j)*F (e none-1)) (stepRows e j)
    (row_first _ _ (by omega)) (row_velocity_invariant _ _ _ (by omega)) hi
    (SeedInvariantScalars.seedRing_mem _ (row_velocity_mem _ _ (by have := hr none; omega)))
    (row_velocity_ne_zero _ _) hz

theorem ordinary_pair_criterion (e : Option ι → ℕ) (hr : ∀ i, 3 ≤ e i)
    (he : Function.Injective e) (h : LinearIndependent ℚ (velocities₁ e))
    (j : ℕ) (hj : 2 ≤ j) : AlgebraicIndependent E (ordinaryPair e j) := by
  let f : Option ι × Bool → Option (ι ⊕ Option ι) :=
    fun z ↦ if z.2 then z.1.map Sum.inl else some (.inr z.1)
  have hf : Function.Injective f := by
    rintro ⟨_|i,_|_⟩ ⟨_|l,_|_⟩ h' <;> simp [f] at h' ⊢ <;> assumption
  apply independent_of_mem_adjoin ((restore e hr he h j hj).comp f hf)
  let A := Algebra.adjoin E (Set.range (ordinaryPair e j))
  have hm (i : Option ι) (b : Bool) :
      rationalLift (U (e i-1) (if b then j else 1)) ∈ A := by
    rw [U,rationalLift_apply,lift_mk,Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ e i)]
    exact Algebra.subset_adjoin (Set.mem_range_self (i,b))
  rintro ⟨i,_|_⟩
  · exact hm i false
  · cases i with
    | none => exact hm none true
    | some i =>
      exact GeneralCompanionAnchor.First.relative_coordinate_mem A j (e (some i)-1) (e none-1)
        (by have := hr (some i); omega) (by have := hr none; omega) (hm (some i) true) (hm none true)

end
end BinomialPowerSums.CompleteMixed
