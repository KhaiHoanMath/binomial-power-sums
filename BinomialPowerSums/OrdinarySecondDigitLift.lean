import BinomialPowerSums.OrdinarySecondDigitRows
import BinomialPowerSums.CoincidentOrdinaryFirst

/-!
# Common denominators for the two-digit expansion

One integer `M = lcm(1,…,p²−1)` clears the entire two-digit range.
The quotient `D = M/p` is a unit at the prime and clears all high and
low digit rows. This choice permits coefficientwise lifting of the
expansion, including at deformation degree zero.
-/

namespace BinomialPowerSums.Coincident.OrdinarySquare

open Finset PowerSeries Companions Companions.OddBlocks LucasRelations

noncomputable section

variable {p a b r : ℕ}

def modulus (p : ℕ) := Nat.lcmUpto (p^2-1)
def den (p : ℕ) := modulus p / p
def weights (p i : ℕ) : R p := (modulus p / (i+1) : ℕ)
def shortWeights (p i : ℕ) : R p := (den p / (i+1) : ℕ)

private theorem range_le (hp : p.Prime) : p ≤ p^2-1 := by
  have h : p+1 ≤ p^2 := by nlinarith [hp.two_le]
  omega

theorem digits_le (ha : a < p) (hb : b < p) : p*a+b ≤ p^2-1 := by
  have h := Nat.mul_le_mul_left p ha
  rw [Nat.mul_succ] at h
  rw [sq]
  omega

theorem prime_den (hp : p.Prime) : p * den p = modulus p :=
  Nat.mul_div_cancel' (Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,range_le hp⟩ : p ∈ Icc 1 (p^2-1)))

theorem den_unit (hp : p.Prime) : ¬p ∣ den p := by
  have h := primePower_lcm_unit (p := p) (a := 1) (N := p^2-1) hp
    (by rw [pow_one]; exact range_le hp) (by
      exact Nat.sub_lt (pow_pos hp.pos _) Nat.one_pos)
  simpa only [pow_one,den,modulus] using h

theorem den_clears (hp : p.Prime) (h : b+1 < p) : b+1 ∣ den p := by
  apply Nat.dvd_of_mul_dvd_mul_left hp.pos
  rw [prime_den hp]
  have hle : p*(b+1) ≤ p^2-1 := by simpa using digits_le h hp.pos
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.mul_pos hp.pos (Nat.succ_pos b),hle⟩ :
    p*(b+1) ∈ Icc 1 (p^2-1))

theorem weights_cleared (hp : p.Prime) (ha : a < p) (hb : b < p) :
    Cleared p (p*a+b) (den p) (weights p) := by
  intro i hi
  have hd : i+1 ∣ modulus p := succ_dvd_rowLCM (hi.trans_le (digits_le ha hb))
  rw [weights, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ← Nat.cast_mul, prime_den hp]

theorem contract_weights (hp : p.Prime) : contract p (weights p) = shortWeights p := by
  funext i
  rw [contract, weights, shortWeights, Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos _)),
    ← prime_den hp, Nat.mul_div_mul_left _ _ hp.pos]

theorem signed_uniform (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (ha : a < p) (hb : b < p) :
    row (-1) r (p*a+b) (weights p) =
      C ((signedRow r b:R p) + p*a*correction (-1) p r b) * row (-1) r a (shortWeights p) +
      C ((p:R p)*Q p r b) * marked (-1) r a (den p:R p) (shortWeights p) := by
  rw [signed_digits hp ho hr hb (weights_cleared hp ha hb), contract_weights hp]

theorem ordinary_uniform (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (ha : a < p) (hb : b < p) :
    row 1 r (p*a+b) (weights p) =
      C ((ordinary r b:R p) + p*a*S p r b) * row 1 r a (shortWeights p) := by
  rw [ordinary_digits hp ho hr hb (weights_cleared hp ha hb), contract_weights hp]

/-- Simultaneous integral and modular representatives of a deformation coefficient. -/
theorem lift_row (e : ℤ) (p r n d m : ℕ) (hd : ∀ i < n,i+1 ∣ m) :
    ∃ z : ℤ, (m:ℚ)^d * coeff d (row e r n reciprocalWeight) = z ∧
      (z:R p) = coeff d (row e r n (fun i ↦ ((m/(i+1):ℕ):R p))) := by
  let w (i : ℕ) : ℤ := (m/(i+1) : ℕ)
  refine ⟨coeff d (row e r n w),?_,?_⟩
  · simpa only [coeff_rescale,coeff_map,Int.coe_castRingHom] using congrArg (coeff d)
      (rescale_row_eq_integer e r n m hd)
  · have h := coeff_map (Int.castRingHom (R p)) d (row e r n w)
    simpa only [map_row,w,Int.coe_castRingHom,Int.cast_natCast] using h.symm

theorem lift_long (e : ℤ) (r d : ℕ) (ha : a < p) (hb : b < p) :
    ∃ z : ℤ, (modulus p:ℚ)^d * coeff d (row e r (p*a+b) reciprocalWeight) = z ∧
      (z:R p) = coeff d (row e r (p*a+b) (weights p)) :=
  lift_row e p r (p*a+b) d (modulus p) fun _ hi ↦ succ_dvd_rowLCM (hi.trans_le (digits_le ha hb))

theorem lift_short (e : ℤ) (r d : ℕ) (hp : p.Prime) (ha : a < p) :
    ∃ z : ℤ, (den p:ℚ)^d * coeff d (row e r a reciprocalWeight) = z ∧
      (z:R p) = coeff d (row e r a (shortWeights p)) :=
  lift_row e p r a d (den p) fun _ hi ↦ den_clears hp (by omega)

theorem lift_harmonic (r : ℕ) (hp : p.Prime) (hb : b < p) :
    ∃ h : ℤ, (den p:ℚ)*harmonicCorrection r b = h ∧
      (h:R p) = (den p:R p)*S p r b := by
  have hd : ∀ i < b, i+1 ∣ den p := fun _ hi ↦ den_clears hp (by omega)
  let v (i : ℕ) : ℤ := (den p/(i+1):ℕ)
  refine ⟨harmonicRow r b v, harmonicRow_clear r b (den p) hd, ?_⟩
  rw [ordinarySquare_harmonic, ← harmonicRow_scale]
  have hmap := harmonicRow_map (Int.castRingHom (R p)) r b v
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  apply harmonicRow_congr
  intro i hi
  have hu := unit hp (Nat.succ_pos i) (show i+1 < p by omega)
  apply hu.mul_left_cancel
  simp only [v, Int.cast_natCast, inv]
  rw [mul_left_comm ((i+1:ℕ):R p) (den p:R p), ZMod.mul_inv_of_unit _ hu, mul_one,
    ← Nat.cast_mul, Nat.mul_div_cancel' (hd i hi)]

end
end BinomialPowerSums.Coincident.OrdinarySquare
