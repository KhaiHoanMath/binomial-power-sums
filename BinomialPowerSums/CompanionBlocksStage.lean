import BinomialPowerSums.CompanionBlocksCorrection

/-!
# A simultaneous recovery step with two recurring ordinary rows

At the first step the retained invariant is the quadratic correction,
and the distinguished moving coordinate is the pair velocity. Later,
the velocity itself is retained and the relative row is recovered by
its nonzero derivative. The same triangular change of coordinates works
at all stages, including an empty group of newly selected exponents.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


/-- The retained parameter after k stages. -/
def retained (p q k : ℕ) : ℚ⟦X⟧ :=
  if k=0 then corrected p q else velocity p q

def moving (j p q : ℕ) : ℚ⟦X⟧ :=
  if j=1 then velocity p q else relative j p q

def speed (j p q : ℕ) : ℚ⟦X⟧ :=
  if j=1 then C (gap p q) else velocity p q

private theorem moving_first (j p q : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First (2*j-1) (moving j p q) (speed j p q) := by
  by_cases he : j=1
  · subst j
    exact velocity_first p q hp (by omega)
  · rw [moving,speed,if_neg he,if_neg he]
    exact relative_first j p q hj hp (by omega)

private theorem speed_first (j p q : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First (2*j-1) (speed j p q) 0 := by
  by_cases he : j=1
  · subst j
    exact WeightedPrimeBlocks.First.rational_constant (by decide : 0 < 1) _
  · rw [speed,if_neg he]
    exact (velocity_first p q hp (by omega)).raise (by omega)

private theorem speed_ne (j p q : ℕ) (hpq : p < q) : speed j p q ≠ 0 := by
  rw [speed]
  split
  · intro h
    exact gap_ne hpq (by simpa using congrArg (constantCoeff (R:=ℚ)) h)
  · exact velocity_ne hpq

private theorem retained_first (p q k : ℕ) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First (2*(k+1)-1) (retained p q k) 0 := by
  by_cases he : k=0
  · subst k
    exact corrected_first p q hp hpq
  · rw [retained,if_neg he]
    exact (velocity_first p q hp (by omega)).raise (by omega)

private theorem lifted_constant (A : Subalgebra (field seeds) L) (c : ℚ) :
    rationalLift (C c) ∈ A := by
  rw [rationalLift_C]
  exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)

private theorem lifted_relative (A : Subalgebra (field seeds) L) (j p q : ℕ)
    (hp : 3 ≤ p) (hq : 3 ≤ q)
    (ha : rationalLift (U (p-1) j) ∈ A) (hb : rationalLift (U (q-1) j) ∈ A) :
    rationalLift (relative j p q) ∈ A :=
  GeneralCompanionAnchor.First.relative_coordinate_mem A j (q-1) (p-1)
    (by omega) (by omega) hb ha

/-- Recover the two reference rows and the freshly assigned group at
index k+1, preserving every other supplied invariant. -/
theorem recover_stage {ι κ : Type*} [Finite ι] [Finite κ]
    (p q k : ℕ) (hp : 3 ≤ p) (hpq : p < q)
    (r : ι → ℕ) (hr : ∀ i,3 ≤ r i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,WeightedPrimeBlocks.First (2*(k+1)-1) (v i) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (remainder p q (r i)))
        (fun o : Option κ => rationalLift (o.elim (retained p q k) v)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option (Option ι) => rationalLift
        (o.elim (U (p-1) (k+1)) (fun a =>
          a.elim (U (q-1) (k+1)) (fun i => U (r i-1) (k+1)))))
        (fun o : Option κ => rationalLift (o.elim (velocity p q) v))) := by
  let j := k+1
  have hj : 0 < j := Nat.succ_pos _
  let w : Option κ → ℚ⟦X⟧ := fun o => o.elim (retained p q k) v
  have hw (o : Option κ) : WeightedPrimeBlocks.First (2*j-1) (w o) 0 := by
    cases o
    · exact retained_first p q k hp hpq
    · exact hv _
  have hmem : liftQ (speed j p q) ∈ SeedInvariantScalars.coefficientRing w := by
    by_cases he : j=1
    · rw [speed,if_pos he,liftQ,PowerSeries.map_C]
      exact (SeedInvariantScalars.coefficientRing w).algebraMap_mem _
    · have he' : speed j p q=w none := by
        change speed j p q=retained p q k
        rw [speed,retained,if_neg he,if_neg (by omega : k≠0)]
      rw [he']
      exact SeedInvariantScalars.invariant_mem w none
  have hh (i : ι) : WeightedPrimeBlocks.First (2*j-1) (remainder p q (r i)) 0 := by
    have h := WeightedPrimeBlocks.First.of_full (remainder_first p q (r i) hp hpq (hr i))
    by_cases he : j=1
    · rw [he]
      exact h
    · exact h.raise (by omega)
  have hx := moving_first j p q hj hp hpq
  have hy := fun i => residual_first j p q (r i) hj hp hpq (hr i)
  have hodd := GradedPrimeFlow.affine_replace
    (operation (2*j-1) (by omega)) (operation_silent _ (by omega))
    (moving j p q) (speed j p q) (fun i => residual j p q (r i))
    (fun i => remainder p q (r i)) w hx (speed_first j p q hj hp hpq)
    hy hh hw hmem (speed_ne j p q hpq) hi
  let z : Option ι ⊕ Option κ → ℚ⟦X⟧ := Sum.elim (fun o =>
    o.elim (moving j p q) (fun i => residual j p q (r i))) w
  have hz : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz₀ (i) : WeightedPrimeBlocks.First (2*j) (z i) 0 := by
    rcases i with (_|i) | o
    · exact hx.raise (by omega)
    · exact (hy i).raise (by omega)
    · exact (hw o).raise (by omega)
  have heven := GradedPrimeFlow.constant_replace
    (operation (2*j) (by omega)) (operation_silent _ (by omega))
    (U (p-1) j) (C (HigherIndex.amplitude (p-1) j)*F (p-1)) z
    (row_first (p-1) j hj) (row_velocity_invariant (p-1) j (2*j) (by omega)) hz₀
    (SeedInvariantScalars.seedRing_mem z (row_velocity_mem (p-1) j (by omega)))
    (row_velocity_ne_zero (p-1) j) hz
  let e : Option (Option ι) ⊕ Option κ → Option (Option ι ⊕ Option κ) :=
    Sum.elim (fun o => o.elim none (fun i => some (Sum.inl i)))
      (fun o => some (Sum.inr o))
  have he : Function.Injective e := by
    rintro ((_ | i) | a) ((_ | l) | b) h <;> simp [e] at h ⊢ <;> assumption
  apply independent_of_mem_adjoin (heven.comp e he)
  let original : Option (Option ι) ⊕ Option κ → L :=
    Sum.elim (fun o => rationalLift (o.elim (U (p-1) j)
      (fun a => a.elim (U (q-1) j) (fun i => U (r i-1) j))))
      (fun o => rationalLift (o.elim (velocity p q) v))
  let A := Algebra.adjoin (field seeds) (Set.range original)
  have hm (i) : original i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  have hu : rationalLift (velocity p q) ∈ A := hm (Sum.inr none)
  have hP : rationalLift (U (p-1) j) ∈ A := hm (Sum.inl none)
  have hQ := lifted_relative A j p q hp (by omega) hP (hm (Sum.inl (some none)))
  rintro ((_ | (_ | i)) | (_ | l))
  · exact hP
  · change rationalLift (moving j p q) ∈ A
    rw [moving]
    split
    · exact hu
    · exact hQ
  · change rationalLift (residual j p q (r i)) ∈ A
    rw [residual,map_sub,map_mul]
    exact A.sub_mem
      (lifted_relative A j p (r i) hp (hr i) hP (hm (Sum.inl (some (some i)))))
      (A.mul_mem (lifted_constant A _) hQ)
  · change rationalLift (retained p q k) ∈ A
    by_cases he : k=0
    · subst k
      change rationalLift (corrected p q) ∈ A
      rw [corrected,map_sub,map_mul,map_pow]
      exact A.sub_mem (A.mul_mem (lifted_constant A _) hQ) (A.pow_mem hu 2)
    · rw [retained,if_neg he]
      exact hu
  · exact hm (Sum.inr (some l))

end
end BinomialPowerSums.Coincident.CompanionBlocks
