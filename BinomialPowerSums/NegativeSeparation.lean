import BinomialPowerSums.NegativeContour
import BinomialPowerSums.CertificateNegativeReduction
import BinomialPowerSums.CenteredMixedMoments

/-! # The polynomial separation theorem at a negative binomial row

The index set is the actual set of shifts below j. Translating each
line to the center of its rising product puts the simultaneous moment
identities in the form of the mixed determinant theorem. The argument
covers both signs of the difference, including the resonant case.
-/
namespace BinomialPowerSums.RationalCertificate.Negative
open Polynomial Finset NegativeKernel
noncomputable section

private theorem separate {r q m j c δ : ℕ} (hq : q = 1 ∨ q = 2) (hc : c < δ)
    (he : ∀ i : Fin (m+1), q*i.val < j → Even (j-1-q*i.val) → c = 0)
    (ho : ∀ i : Fin (m+1), q*i.val < j → Odd (j-1-q*i.val) → r % 2 = δ % 2)
    (hr : δ + 2*((j+q-1)/q-1) ≤ r)
    (η : ℚ) (hη : η = (-1:ℚ)^(δ+c)) :
    Separates r q m j η (δ + 2*((j+q-1)/q-1)) := by
  classical
  let S := univ.filter (fun i : Fin (m+1) ↦ q*i.val < j)
  let h (i : S) := j - 1 - q*i.val.val
  have hlt (i : S) : q*i.val.val < j := (mem_filter.mp i.property).2
  have hinj : Function.Injective h := by
    intro u v huv
    have hu := hlt u
    have hv := hlt v
    apply Subtype.ext
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    unfold h at huv
    omega
  have hcard : Fintype.card S ≤ (j+q-1)/q := by
    let e (i : S) : Fin ((j+q-1)/q) := ⟨i.val.val, by
      have hi := hlt i
      rcases hq with hq|hq <;> rw [hq] at hi ⊢ <;> omega⟩
    have hi : Function.Injective e := fun u v huv ↦ Subtype.ext (Fin.ext (congrArg (fun b : Fin ((j+q-1)/q) ↦ b.val) huv))
    simpa using Fintype.card_le_of_injective e hi
  intro W a hW heq
  have hsum : rowCombination r q j a =
      ∑ i : S, C (a i.val) * risingRows r (h i) := by
    exact (sum_attach S (fun i ↦ C (a i) * risingRows r (j-1-q*i.val))).symm
  have hzero := MixedMoments.centered_independent (r:=r) (c:=c) (δ:=δ) hinj hc
    (by omega) (fun i ↦ he i.val (hlt i)) (fun i ↦ ho i.val (hlt i))
    (fun i ↦ (a i.val:ℂ))
  have hz : ∀ i : S, (a i.val : ℂ) = 0 := by
    apply hzero
    intro s hs
    have hs' : δ + 2*s ≤ δ + 2*((j+q-1)/q-1) := by omega
    have he' : η = (-1:ℚ)^(δ+2*s+c) := by
      rw [hη, show δ+2*s+c = δ+c+2*s by omega, pow_add _ (δ+c) (2*s), pow_mul]
      norm_num
    have hc' : c < δ + 2*s := by omega
    have ht := difference_zero W c (δ+2*s) hc' ((pow_dvd_pow X hs').trans hW) η he'
    rw [heq, hsum, combination _ _ _ _ hc'] at ht
    refine Eq.trans ?_ ht
    apply sum_congr rfl
    intro i _
    rw [rising_center r (h i) c (δ+2*s) hc' (hs'.trans hr)]
  rw [hsum]
  apply sum_eq_zero
  intro i _
  have hi : a i.val = 0 := by exact_mod_cast hz i
  rw [hi, map_zero, zero_mul]


private theorem sign_parity (r : ℕ) : (-1:ℚ)^r = (-1:ℚ)^(r%2) := by
  conv_lhs => rw [show r = r%2 + 2*(r/2) by omega]
  rw [pow_add, pow_mul]
  norm_num

/-- Proposition A.4, including every ordinary exponent and every
minimum-width polynomial recurrence with a certificate. -/
theorem ordinary_bounds {r m : ℕ} (hr : 0 < r) (hm : m = (r+1)/2)
    {p : Fin (m+1) → ℚ[X]} {A : ℚ[X][X]} (hA : PolynomialCertificate 1 r 1 p A) :
    NegativeRowBounds r 1 p A := by
  refine bounds_of_separation hA one_ne_zero hr Nat.one_pos ?_
  intro j hj hl hj'
  norm_num [expectedPower] at hj' hl
  let δ := 2 - r%2
  have hd : 0 < δ := by dsimp [δ]; omega
  have hb : expectedPower r 1 m j + 2*(δ + 2*((j+1-1)/1-1)) ≤ r+1 := by
    norm_num [expectedPower, δ]; omega
  refine ⟨δ + 2*((j+1-1)/1-1), by omega, hb, ?_⟩
  refine separate (Or.inl rfl) hd (by intros; rfl) ?_ (by omega) _ ?_
  · intro i hi ho
    dsimp [δ]; omega
  · rw [one_mul, sign_parity]
    rcases Nat.mod_two_eq_zero_or_one r with h|h <;> norm_num [δ,h]

/-- Proposition A.4 for the normalized alternating family. -/
theorem alternating_bounds {r m : ℕ} (hr : 2 ≤ r) (hm : m = r/2)
    {p : Fin (m+1) → ℚ[X]} {A : ℚ[X][X]} (hA : PolynomialCertificate (-1) r 2 p A) :
    NegativeRowBounds r 2 p A := by
  refine bounds_of_separation hA (by norm_num) (by omega) (by decide) ?_
  intro j hj hl hj'
  norm_num [expectedPower] at hj'
  let c := 1 - j%2
  let δ := 1 + r%2 + c
  have hd : c < δ := by dsimp [δ]; omega
  have hb : expectedPower r 2 m j + 2*(δ + 2*((j+2-1)/2-1)) ≤ r+1 := by
    norm_num [expectedPower, δ, c]; omega
  refine ⟨δ + 2*((j+2-1)/2-1), by omega, hb, ?_⟩
  refine separate (Or.inr rfl) hd ?_ ?_ (by omega) _ ?_
  · intro i hi he
    rw [Nat.even_iff] at he
    dsimp [c]
    omega
  · intro i hi ho
    rw [Nat.odd_iff] at ho
    dsimp [δ,c]
    omega
  · rw [sign_parity r, show δ+c = 1+r%2+2*c by dsimp [δ]; omega, pow_add, pow_mul, pow_add]
    norm_num

end
end BinomialPowerSums.RationalCertificate.Negative
