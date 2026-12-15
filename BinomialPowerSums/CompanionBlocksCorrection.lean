import BinomialPowerSums.CompanionBlocksVelocities

/-!
# Preserving the velocity of a prescribed pair

The first relative coordinate x and the pair velocity u satisfy
D x = u and D u = q-p. Hence 2(q-p)x-u² is fixed by D. The second
Leibniz operation detects this invariant while fixing the remaining
harmonic velocities and any zero-constant odd harmonic family.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def relative (j p q : ℕ) : ℚ⟦X⟧ :=
  coordinate j (q-1)-coordinate j (p-1)

def residual (j p q r : ℕ) : ℚ⟦X⟧ :=
  relative j p r-C (slope p q r)*relative j p q

def corrected (p q : ℕ) : ℚ⟦X⟧ :=
  C (2*gap p q)*relative 1 p q-velocity p q^2

theorem relative_first (j p q : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    WeightedPrimeBlocks.First (2*j-1) (relative j p q) (velocity p q) := by
  have h (r : ℕ) (hr : 3 ≤ r) :
      WeightedPrimeBlocks.First (2*j-1) (coordinate j (r-1))
        (HarmonicDigits.normalized r-HarmonicDigits.normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      coordinate_first j (r-1) hj (by omega)
  simpa only [relative,velocity,sub_sub_sub_cancel_right] using (h q hq).sub (h p hp)

theorem residual_first (j p q r : ℕ) (hj : 0 < j) (hp : 3 ≤ p) (hpq : p < q)
    (hr : 3 ≤ r) :
    WeightedPrimeBlocks.First (2*j-1) (residual j p q r) (remainder p q r) := by
  rw [remainder_eq p q r hpq]
  simpa only [residual,zero_mul,zero_add] using
    (relative_first j p r hj hp hr).sub
      ((WeightedPrimeBlocks.First.rational_constant (by omega : 0 < 2*j-1)
        (slope p q r)).mul (relative_first j p q hj hp (by omega)))

theorem corrected_first (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) :
    WeightedPrimeBlocks.First 1 (corrected p q) 0 := by
  have hu := velocity_first p q hp (by omega)
  have hx : WeightedPrimeBlocks.First 1 (relative 1 p q) (velocity p q) :=
    relative_first 1 p q (by decide) hp (by omega)
  rw [corrected,pow_two]
  convert ((WeightedPrimeBlocks.First.rational_constant
    (by decide : 0 < 1) (2*gap p q)).mul hx).sub (hu.mul hu) using 1
  rw [map_mul,map_ofNat]
  ring

theorem corrected_second (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) :
    second.graph (corrected p q) (C (2*gap p q*(response q-response p))) := by
  have hu : second.graph (velocity p q) 0 := by
    have h (r : ℕ) (hr : 0 < r) :=
      second_harmonic (normalized_digitLaw r hr).eventual (normalized_first_at r hr)
    simpa only [velocity,sub_zero] using second_sub (h q (by omega)) (h p (by omega))
  have hx : second.graph (relative 1 p q) (C (response q-response p)) := by
    simpa only [relative,Nat.sub_add_cancel (by omega : 1 ≤ p),
      Nat.sub_add_cancel (by omega : 1 ≤ q),← map_sub,sub_sub_sub_cancel_right] using
      second_sub (second_coordinate (q-1) (by omega)) (second_coordinate (p-1) (by omega))
  rw [corrected,pow_two,map_mul C (2*gap p q)]
  simpa only [zero_mul,zero_add,mul_zero,sub_zero] using
    second_sub (second.mul (second_constant (2*gap p q)) hx) (second.mul hu hu)

/-- The zeroth stage retains the corrected pair invariant and all
residual velocities over the entire seed derivative field. -/
theorem initial {ι κ : Type*} [Finite ι]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds) (fun o : Option (ι ⊕ κ) =>
      rationalLift (o.elim (corrected p q)
        (Sum.elim (fun i => remainder p q (r i)) v))) := by
  let z : ι ⊕ κ → ℚ⟦X⟧ := Sum.elim (fun i => remainder p q (r i)) v
  have hi : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    have h := MixedDigits.independent_of_linearIndependent
      (fun i => remainder p q (r i)) v (fun i => remainder_law p q (r i) hp hpq (hr i))
      hv (remainder_independent p q hp hpq r hr hinj hne) hlin
    convert h using 1
    funext i
    cases i <;> rfl
  have hzs : ∀ i, second.graph (z i) 0 := by
    rintro (i|k)
    · apply second_harmonic (q:=0) (remainder_law p q (r i) hp hpq (hr i))
      rw [map_zero]
      exact remainder_first p q (r i) hp hpq (hr i)
    · exact second_odd (hv k) (hz k)
  let a := 2*gap p q*(response q-response p)
  have hne₀ : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (gap_ne hpq))
      (sub_pos.mpr (response_strict hp hpq)).ne'
  have ha : liftQ (C a) ∈ SeedInvariantScalars.coefficientRing z := by
    rw [liftQ,PowerSeries.map_C]
    exact (SeedInvariantScalars.coefficientRing z).algebraMap_mem _
  have hca : (C a : ℚ⟦X⟧) ≠ 0 := by
    intro h
    exact hne₀ (by simpa using congrArg (constantCoeff (R:=ℚ)) h)
  exact GradedPrimeFlow.constant_replace second second_silent
    (corrected p q) (C a) z (corrected_second p q hp hpq) (second_constant a)
    hzs ha hca hi

end
end BinomialPowerSums.Coincident.CompanionBlocks
