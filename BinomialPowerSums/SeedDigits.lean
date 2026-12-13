import BinomialPowerSums.Lucas
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Lucas splitting of the two seed series

The signed row factors at each prime. After doubling the row index, a
carry makes the upper block odd, so that both sides of the normalized
congruence vanish. The sign calculation works even at the prime two.
For either family we obtain the series identity with the canonical
truncation of degree strictly less than the prime.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Filter PowerSeries
noncomputable section

/-- The signed row before restricting to even indices and normalizing. -/
def signedRow (r n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), (-1:ℤ)^k * (n.choose k : ℤ)^r

theorem signed_odd (r a : ℕ) : signedRow r (2*a+1) = 0 := by
  have he : signedRow r (2*a+1) = -signedRow r (2*a+1) := by
    unfold signedRow
    rw [← sum_neg_distrib]
    conv_lhs => rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have h := mem_range_succ_iff.mp hi
    have hs : (-1:ℤ)^(2*a+1-i) = (-1:ℤ)^(i+1) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (i+1)]
      congr 1
      omega
    rw [Nat.add_sub_cancel, Nat.choose_symm h, hs, pow_succ]
    ring
  omega

private theorem signed_extended (p r n t : ℕ) (hr : 0 < r) (ht : n+1 ≤ t) :
    ∑ k ∈ range t, (-1:ZMod p)^k * (n.choose k : ZMod p)^r = (signedRow r n : ZMod p) := by
  unfold signedRow
  push_cast
  symm
  apply sum_subset (Finset.range_mono ht)
  intro k _ hk
  have h : n < k := by simpa using hk
  simp [Nat.choose_eq_zero_of_lt h, hr.ne']

/-- Lucas splitting for all signed rows. -/
theorem signed_lucas {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r)
    (a b : ℕ) (hb : b < p) :
    (signedRow r (p*a+b) : ZMod p) = (signedRow r a : ZMod p) * (signedRow r b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← signed_extended p r (p*a+b) (p*(a+1)) hr (by rw [Nat.mul_succ]; omega), sum_blocks]
  calc
    _ = ∑ i ∈ range (a+1), ∑ j ∈ range p,
        ((-1:ZMod p)^i * (a.choose i : ZMod p)^r) *
          ((-1:ZMod p)^j * (b.choose j : ZMod p)^r) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := p*a+b) (k := p*i+j) (p := p)
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj',
        Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb,
        Nat.div_eq_of_lt hj', Nat.add_zero, Nat.add_zero] at he
      have hc := (ZMod.natCast_eq_natCast_iff _ _ p).2 he
      rw [hc, Nat.cast_mul, mul_pow, pow_add, pow_mul, ZMod.pow_card]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [signed_extended p r a _ hr le_rfl, signed_extended p r b _ hr (by omega)]

private theorem alternating_eq (r n : ℕ) :
    alternating r n = (-1:ℤ)^n * signedRow r (2*n) := rfl

/-- Lucas splitting for the normalized alternating seed, including the
carry case `p ≤ 2*b`. -/
theorem alternating_lucas {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r)
    (a b : ℕ) (hb : b < p) :
    (alternating r (p*a+b) : ZMod p) =
      (alternating r a : ZMod p) * (alternating r b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [alternating_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  by_cases ht : 2*b < p
  · rw [show 2*(p*a+b) = p*(2*a)+2*b by ring, signed_lucas hp hr _ _ ht,
      pow_add, pow_mul, ZMod.pow_card]
    ring
  · have hz (x : ℕ) : (signedRow r (p*(2*x+1)+(2*b-p)) : ZMod p) = 0 := by
      rw [signed_lucas hp hr _ _ (by omega), signed_odd, Int.cast_zero, zero_mul]
    have he : 2*(p*a+b) = p*(2*a+1)+(2*b-p) := by
      rw [mul_add, mul_add, mul_one, add_assoc, Nat.add_sub_of_le (le_of_not_gt ht)]
      ring
    have hu : (signedRow r (2*b) : ZMod p) = 0 := by
      simpa [Nat.add_sub_of_le (le_of_not_gt ht)] using hz 0
    rw [he, hz, hu, mul_zero, mul_zero, mul_zero]

/-- A sequence splitting on one digit factors as its first block times
the expanded series. Only the residue-class term can contribute to the convolution. -/
theorem series_of_digits {p : ℕ} (hp : p.Prime) (f : ℕ → ℤ)
    (h : ∀ a b : ℕ, b < p → (f (p*a+b) : ZMod p) = (f a : ZMod p) * (f b : ZMod p)) :
    let F := PowerSeries.mk fun n => (f n : ZMod p)
    F = (PowerSeries.trunc p F : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero F := by
  intro F
  ext n
  rw [coeff_mul]
  rw [sum_eq_single_of_mem (n%p,p*(n/p))
    (HasAntidiagonal.mem_antidiagonal.mpr (Nat.mod_add_div n p))]
  · rw [Polynomial.coeff_coe, coeff_trunc, if_pos (Nat.mod_lt n hp.pos), coeff_expand_mul]
    simp only [F, coeff_mk]
    exact (congrArg (fun i => (f i : ZMod p)) (Nat.div_add_mod n p)).symm.trans
      ((h _ _ (Nat.mod_lt n hp.pos)).trans (mul_comm ..))
  · rintro ⟨i,j⟩ hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    change i+j = n at hij
    rw [Polynomial.coeff_coe, coeff_trunc]
    by_cases hi : i < p
    · have hj : ¬p ∣ j := by
        rintro ⟨k,rfl⟩
        apply hne
        rw [← hij, Nat.add_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
          Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, Nat.add_zero]
      rw [coeff_expand_of_not_dvd _ _ _ hj, mul_zero]
    · rw [if_neg hi, zero_mul]

theorem ordinary_series {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    let F := PowerSeries.mk fun n => ((ordinary r n : ℤ) : ZMod p)
    F = (PowerSeries.trunc p F : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero F := by
  apply series_of_digits hp (fun n => (ordinary r n : ℤ))
  intro a b hb
  simpa using ordinary_lucas hp hr a b hb

theorem alternating_series {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    let F := PowerSeries.mk fun n => (alternating r n : ZMod p)
    F = (PowerSeries.trunc p F : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero F :=
  series_of_digits hp (alternating r) (alternating_lucas hp hr)

theorem trunc_bound {p : ℕ} (hp : p.Prime) (F : PowerSeries (ZMod p)) :
    (PowerSeries.trunc p F).natDegree < p := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  subst p
  exact PowerSeries.natDegree_trunc_lt F k

/-- The polynomial digit relation for the ordinary seed. -/
theorem ordinary_digits {r : ℕ} (hr : 0 < r) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ A : Polynomial (ZMod p), A.natDegree ≤ p ∧
      (PowerSeries.mk fun n => ((ordinary r n : ℤ) : ZMod p)) =
        (A : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero
          (PowerSeries.mk fun n => ((ordinary r n : ℤ) : ZMod p)) :=
  Eventually.of_forall fun _ hp => ⟨_, (trunc_bound hp _).le, ordinary_series hp hr⟩

/-- The polynomial digit relation for the normalized alternating seed. -/
theorem alternating_digits {r : ℕ} (hr : 0 < r) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ A : Polynomial (ZMod p), A.natDegree ≤ p ∧
      (PowerSeries.mk fun n => (alternating r n : ZMod p)) =
        (A : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero
          (PowerSeries.mk fun n => (alternating r n : ZMod p)) :=
  Eventually.of_forall fun _ hp => ⟨_, (trunc_bound hp _).le, alternating_series hp hr⟩

end
end BinomialPowerSums.LucasRelations
