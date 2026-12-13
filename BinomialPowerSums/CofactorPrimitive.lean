import BinomialPowerSums.CofactorEndpoints
import BinomialPowerSums.CertificateSupport

/-! # The degree of the primitive least-width relation

A recurrence of the same width as a primitive one is a polynomial
multiple of it. Eliminate the first shift, apply the endpoint criterion
to show that every remaining coefficient vanishes, then use primitivity
in the polynomial ring to remove the possible denominator.
-/

namespace BinomialPowerSums.Cofactor

open Filter Finset Polynomial
open RationalCertificate (rowDegree)

variable {m : ℕ}

/-- An eventual polynomial relation in the binomial row variable. The
weights are all `1` for the ordinary seed and `(-1)^i` for the normalized
alternating seed. -/
def RowRelation (w : Fin (m+1) → ℚ) (t f : ℕ → ℚ) (p : Fin (m+1) → ℚ[X]) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∑ i, w i * (p i).eval (t n) * f (n+i.val) = 0

/-- The endpoint criterion makes every relation of the prescribed width
a polynomial multiple of any primitive one. -/
theorem multiple_of_primitive (w : Fin (m+1) → ℚ) (t f : ℕ → ℚ)
    (hwidth : ∀ P, (∃ i, P i ≠ 0) → RowRelation w t f P → P 0 ≠ 0)
    (p q : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1) (hq : ∃ i, q i ≠ 0)
    (hprec : RowRelation w t f p) (hqrec : RowRelation w t f q) :
    ∃ d : ℚ[X], d ≠ 0 ∧ ∀ i, q i = p i * d := by
  have hp0 : p 0 ≠ 0 := by
    obtain ⟨i, _, hi⟩ := Finset.gcd_ne_zero_iff.mp (show univ.gcd p ≠ 0 by rw [hp]; simp)
    exact hwidth p ⟨i, hi⟩ hprec
  let s (i : Fin (m+1)) := q i * p 0 - p i * q 0
  have hs : RowRelation w t f s := by
    filter_upwards [hprec, hqrec] with n hpn hqn
    calc
      _ = (∑ i, w i * (q i).eval (t n) * f (n+i.val)) * (p 0).eval (t n) -
          (∑ i, w i * (p i).eval (t n) * f (n+i.val)) * (q 0).eval (t n) := by
        rw [sum_mul, sum_mul, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        simp only [s, eval_sub, eval_mul]
        ring
      _ = 0 := by rw [hpn, hqn, zero_mul, zero_mul, sub_zero]
  have hcross (i : Fin (m+1)) : q i * p 0 = p i * q 0 := by
    by_contra hi
    exact hwidth s ⟨i, sub_ne_zero.mpr hi⟩ hs (by simp [s, mul_comm])
  have hd : p 0 ∣ univ.gcd (fun i ↦ p i * q 0) := by
    apply Finset.dvd_gcd
    intro i _
    rw [← hcross i]
    exact dvd_mul_left _ _
  rw [Finset.gcd_mul_right, hp, one_mul, dvd_normalize_iff] at hd
  obtain ⟨d, hd⟩ := hd
  have heq (i : Fin (m+1)) : q i = p i * d := by
    apply mul_right_cancel₀ hp0
    rw [hcross, hd]
    ring
  refine ⟨d, ?_, heq⟩
  obtain ⟨i, hi⟩ := hq
  exact fun hz ↦ hi (by rw [heq, hz, mul_zero])

/-- Passing from a nonzero polynomial multiple back to its primitive
coefficient vector cannot increase the maximal row degree. -/
theorem rowDegree_le_of_multiple (p q : Fin (m+1) → ℚ[X])
    (h : ∃ d : ℚ[X], d ≠ 0 ∧ ∀ i, q i = p i * d) : rowDegree p ≤ rowDegree q := by
  obtain ⟨d, hd, heq⟩ := h
  unfold rowDegree
  apply Finset.sup_le
  intro i hi
  refine le_trans ?_ (Finset.le_sup (f := fun j ↦ (q j).natDegree) hi)
  by_cases hpi : p i = 0
  · simp [hpi]
  rw [heq i, natDegree_mul hpi hd]
  exact Nat.le_add_right _ _

/-- The degree estimate for any nonzero ordinary relation at minimal width
also holds for the primitive relation in binomial rows. -/
theorem ordinary_primitive_le {r m : ℕ} (hr : 0 < r) (hm : m = (r+1)/2)
    (p q : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1) (hq : ∃ i, q i ≠ 0)
    (hprec : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ) * (ordinary r (n+i.val) : ℚ) = 0)
    (hqrec : ∀ᶠ n : ℕ in atTop, ∑ i, (q i).eval (n:ℚ) * (ordinary r (n+i.val) : ℚ) = 0) :
    rowDegree p ≤ rowDegree q := by
  apply rowDegree_le_of_multiple
  refine multiple_of_primitive (fun _ ↦ 1) (fun n ↦ n) (fun n ↦ ordinary r n)
    ?_ p q hp hq ?_ ?_
  · intro P hP hrel
    exact (ordinary_endpoints hr hm P hP (by simpa [RowRelation] using hrel)).1
  · simpa [RowRelation] using hprec
  · simpa [RowRelation] using hqrec

/-- For alternating sums the gcd and degree are taken before the
substitution of the doubled row number. -/
theorem alternating_primitive_le {r m : ℕ} (hr : 2 ≤ r) (hm : m = r/2)
    (p q : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1) (hq : ∃ i, q i ≠ 0)
    (hprec : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(n:ℚ)) *
      (alternating r (n+i.val) : ℚ) = 0)
    (hqrec : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (q i).eval (2*(n:ℚ)) *
      (alternating r (n+i.val) : ℚ) = 0) :
    rowDegree p ≤ rowDegree q := by
  apply rowDegree_le_of_multiple
  exact multiple_of_primitive (fun i ↦ (-1:ℚ)^i.val) (fun n ↦ 2*(n:ℚ))
    (fun n ↦ alternating r n) (fun P hP hrel ↦ (alternating_endpoints hr hm P hP hrel).1)
    p q hp hq hprec hqrec

end BinomialPowerSums.Cofactor
