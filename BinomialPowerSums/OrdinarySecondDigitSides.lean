import BinomialPowerSums.OrdinarySecondDigitChoose

/-!
# Contracting the nonsingular factors of a deformed binomial row

In a full block of length `p`, the geometric factors at nonmultiples of
`p` cancel modulo the square. The last factor carries the high-digit
deformation. A remaining incomplete block contributes one linear term.
-/

namespace BinomialPowerSums.Coincident.OrdinarySquare

open Finset PowerSeries Companions Companions.OddBlocks
noncomputable section

variable {p N c k : ℕ} {D : R p} {w : ℕ → R p}

/-- Weights that solve the cleared reciprocal equations up to row `N`.
The equations deliberately leave their values at multiples of `p`
underdetermined. -/
def Cleared (p N : ℕ) (D : R p) (w : ℕ → R p) : Prop :=
  ∀ i < N, ((i+1:ℕ):R p) * w i = (p:R p)*D

/-- The high-digit weights are the original weights at multiples of `p`. -/
def contract (p : ℕ) (w : ℕ → R p) (i : ℕ) := w (p*(i+1)-1)

private theorem shifted_weight (hp : p.Prime) (hw : Cleared p N D w)
    (hk : k+1 < p) (hn : p*c+k < N) :
    w (p*c+k) = p*D*inv p k := by
  have hu := unit hp (Nat.succ_pos k) hk
  have hv : IsUnit ((p*c+k+1 : ℕ) : R p) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_right p c)]
    exact fun h ↦ hk.not_ge (Nat.le_of_dvd (by omega) h)
  have he : ((k+1 : ℕ) : R p) * (p*D*inv p k) = p*D := by
    rw [mul_left_comm, inv, ZMod.mul_inv_of_unit _ hu, mul_one]
  apply hv.mul_left_cancel
  rw [hw _ hn, Nat.add_assoc, Nat.cast_add, Nat.cast_mul, add_mul, he]
  linear_combination -((c:R p) * D * inv p k) * nil p

private theorem tail (hp : p.Prime) (hw : Cleared p N D w)
    (hk : k < p) (hn : p*c+k ≤ N) :
    side w (p*c+k) = side w (p*c) * side (fun i ↦ p*D*inv p i) k := by
  unfold side
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [shifted_weight hp hw (by omega : i+1<p) (by omega : p*c+i<N)]

private theorem cancel_complete (hp : p.Prime) (ho : 2 < p) (D : R p) :
    side (fun i ↦ p*D*inv p i) (p-1) = 1 := by
  have h := short (p := p) 1 (p-1) 0 D
  simp only [side, range_zero, prod_empty, mul_one, pow_one, H, sum_empty,
    Nat.cast_one, sub_zero, one_mul] at h
  have hz : (p:R p)*D*(∑ i ∈ range (p-1), inv p i) = 0 := by
    rw [mul_right_comm, ← H, prime_harmonic hp ho, zero_mul]
  rw [hz, map_zero, zero_mul, add_zero] at h
  exact h

private theorem full (hp : p.Prime) (ho : 2 < p) (hw : Cleared p N D w)
    (hn : p*c ≤ N) : side w (p*c) = side (contract p w) c := by
  induction c with
  | zero => simp [side]
  | succ c ih =>
    rw [Nat.mul_succ] at hn
    have he : p*(c+1) = p*c+(p-1)+1 := by rw [Nat.mul_succ]; omega
    have hs {v : ℕ → R p} (i : ℕ) : side v (i+1) = side v i * geometric (v i) :=
      Finset.prod_range_succ _ _
    rw [he, hs, tail hp hw (by omega : p-1 < p) (by omega), cancel_complete hp ho,
      mul_one, ih (by omega), hs c, contract, he, Nat.add_sub_cancel]

/-- Contraction of a complete string of prime blocks followed by a short tail. -/
theorem side_digits (hp : p.Prime) (ho : 2 < p) (hw : Cleared p N D w)
    (hk : k < p) (hn : p*c+k ≤ N) :
    side w (p*c+k) = side (contract p w) c * side (fun i ↦ p*D*inv p i) k := by
  rw [tail hp hw hk hn, full hp ho hw (by omega)]

theorem sides_digits {a b r : ℕ} (hp : p.Prime) (ho : 2 < p) (hb : b < p)
    (hw : Cleared p (p*a+b) D w) (hc : c ≤ a) (hk : k ≤ b) :
    (side w (p*c+k) * side (fun i ↦ -w i) (p*a+b-(p*c+k)))^r =
      (side (contract p w) c * side (fun i ↦ -contract p w i) (a-c))^r *
        (1 + C ((p:R p)*D*T p r b k)*X) := by
  have hpc := Nat.mul_le_mul_left p hc
  have he : p*a+b-(p*c+k) = p*(a-c)+(b-k) := by rw [Nat.mul_sub_left_distrib]; omega
  have hv : Cleared p (p*a+b) (-D) (fun i ↦ -w i) := by
    intro i hi
    rw [mul_neg, hw i hi, mul_neg]
  rw [he, side_digits hp ho hw (hk.trans_lt hb) (by omega),
    side_digits hp ho hv ((Nat.sub_le b k).trans_lt hb) (by omega)]
  rw [mul_mul_mul_comm, mul_pow]
  have hneg : (fun i ↦ (p:R p)* -D*inv p i) = fun i ↦ -(p*D*inv p i) := by
    funext i
    rw [mul_neg, neg_mul]
  rw [hneg, short]
  rfl

end
end BinomialPowerSums.Coincident.OrdinarySquare
