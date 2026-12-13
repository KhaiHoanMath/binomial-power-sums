import BinomialPowerSums.SharedPrimeOdd
import BinomialPowerSums.HalfPrime

/-! # The first-order harmonic term at an odd residual row -/

namespace BinomialPowerSums.Companions.OddBlocks

open Finset PowerSeries

noncomputable section

abbrev R (p : ℕ) := ZMod (p^2)

def inv (p i : ℕ) : R p := ((i+1 : ℕ) : R p)⁻¹
def H (p k : ℕ) : R p := ∑ i ∈ range k, inv p i

variable {p b k : ℕ}

theorem nil (p : ℕ) : (p : R p)^2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]

theorem unit (hp : p.Prime) (hk : 0 < k) (hlt : k < p) : IsUnit (k : R p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    (fun h ↦ hlt.not_ge (Nat.le_of_dvd hk h))

private theorem step (hp : p.Prime) (hb : b < p) (hk : 0 < k) (hkb : k ≤ b) :
    (k : R p) * H p k = k * H p (k-1) + 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [H, sum_range_succ, Nat.succ_sub_one, mul_add, inv,
    ZMod.mul_inv_of_unit _ (unit hp hk (hkb.trans_lt hb))]
  rfl

/-- First-order binomial expansion over `ℤ/p²ℤ`. -/
theorem choose_shift (hp : p.Prime) (hb : b < p) (hk : k ≤ b) :
    ((p+b).choose k : R p) =
      (b.choose k : R p) * (1 + p * (H p b - H p (b-k))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply (unit hp (by omega : 0 < k+1) (hk.trans_lt hb)).mul_right_cancel
    rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul, ih (by omega),
      mul_right_comm (b.choose (k+1) : R p), ← Nat.cast_mul (b.choose (k+1)), Nat.choose_succ_right_eq, Nat.cast_mul,
      show p+b-k=p+(b-k) by omega, Nat.cast_add,
      show b-(k+1)=b-k-1 by omega]
    have ht := step hp hb (by omega : 0 < b-k) (Nat.sub_le b k)
    linear_combination (b.choose k : R p) * ((H p b - H p (b-k)) * nil p - (p:R p) * ht)

theorem nil_add_pow {A : Type*} [CommRing A] {u : A} (hu : u^2 = 0) (r : ℕ) :
    (1 + u)^r = 1 + (r:A)*u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (r : A)*hu

theorem choose_shift_pow (hp : p.Prime) (hb : b < p) (hk : k ≤ b) (r : ℕ) :
    ((p+b).choose k : R p)^r =
      (b.choose k : R p)^r * (1 + r * (p * (H p b - H p (b-k)))) := by
  rw [choose_shift hp hb hk, mul_pow, nil_add_pow (by rw [mul_pow, nil, zero_mul])]

/-- The lcm weights in the two short blocks coincide modulo the square. -/
theorem weight_short (hp : p.Prime) (hb : b < p) (hk : k < b) :
    let M := Nat.lcmUpto (p+b)
    let D : R p := (M/p : ℕ)
    let w (i : ℕ) : R p := (M/(i+1) : ℕ)
    w k = p*D*inv p k ∧ w (p+k) = p*D*inv p k := by
  let M := Nat.lcmUpto (p+b)
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) : R p := (M/(i+1) : ℕ)
  have he (i : ℕ) (hi : i < p+b) : ((i+1 : ℕ) : R p)*w i = p*D := by
    have hh : i+1 ∣ M := succ_dvd_rowLCM hi
    simp only [w,D,← Nat.cast_mul,Nat.mul_div_cancel' hpM,Nat.mul_div_cancel' hh]
  have hu := unit hp (Nat.succ_pos k) (show k+1 < p by omega)
  have he' : ((k+1 : ℕ) : R p) * (p*D*inv p k) = p*D := by
    rw [mul_left_comm, inv, ZMod.mul_inv_of_unit _ hu, mul_one]
  change w k = p*D*inv p k ∧ w (p+k) = p*D*inv p k
  constructor
  · exact hu.mul_left_cancel ((he k (by omega)).trans he'.symm)
  · have hu' : IsUnit ((p+k+1 : ℕ) : R p) := by
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
      rw [Nat.add_assoc, Nat.dvd_add_right (dvd_refl _)]
      exact fun h ↦ (show k+1 < p by omega).not_ge (Nat.le_of_dvd (by omega) h)
    apply hu'.mul_left_cancel
    rw [he (p+k) (by omega), Nat.add_assoc, Nat.cast_add, add_mul, he']
    linear_combination -(D * inv p k) * nil p

end

end BinomialPowerSums.Companions.OddBlocks
