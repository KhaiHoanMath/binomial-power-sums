import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Extracting a residue class from a relation among expanded series

For a polynomial of degree less than `p*D`, the terms in the residue class
`b` modulo `p` yield at most `D` shifts after extracting the coefficients
indexed by `p*n+b`. The argument works over any commutative ring.
-/

namespace BinomialPowerSums.LucasRelations

open PowerSeries Finset

variable {R : Type} [CommRing R] {p D b : ℕ}

/-- One coefficient of the extracted product. No primality or Frobenius
hypothesis on the expansion factor is needed. -/
theorem coeff_cartier_product (hp : 0 < p) (hb : b < p)
    (G : PowerSeries R) (Q : Polynomial R) (hq : Q.natDegree < p*D) (n : ℕ) :
    coeff (p*n+b) ((↑Q : PowerSeries R) * expand p hp.ne' G) =
      ∑ j : Fin D, coeff n (X^j.val * G) * Q.coeff (p*j.val+b) := by
  have hle (j : Fin D) (hj : coeff n (X^j.val * G) * Q.coeff (p*j.val+b) ≠ 0) :
      j.val ≤ n := by
    by_contra hn
    rw [coeff_X_pow_mul', if_neg hn, zero_mul] at hj
    exact hj rfl
  have heq (j : Fin D) (hj : j.val ≤ n) :
      coeff n (X^j.val * G) * Q.coeff (p*j.val+b) =
      coeff (p*j.val+b) (↑Q : PowerSeries R) * coeff (p*(n-j.val)) (expand p hp.ne' G) := by
    rw [coeff_X_pow_mul', if_pos hj,Polynomial.coeff_coe,coeff_expand_mul,mul_comm]
  rw [coeff_mul]
  symm
  refine sum_bij_ne_zero (fun j _ _ ↦ (p*j.val+b, p*(n-j.val))) ?_ ?_ ?_ ?_
  · intro j _ hj
    have h := Nat.mul_le_mul_left p (hle j hj)
    change (p*j.val+b, p*(n-j.val)) ∈ antidiagonal (p*n+b)
    rw [mem_antidiagonal]
    dsimp
    rw [Nat.mul_sub]
    omega
  · intro i _ _ j _ _ he
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hp
    exact Nat.add_right_cancel (congrArg Prod.fst he)
  · rintro ⟨u,v⟩ huv hn
    have hu : u + v = p*n+b := mem_antidiagonal.mp huv
    change coeff u (↑Q : PowerSeries R) * coeff v (expand p hp.ne' G) ≠ 0 at hn
    have hdv : p ∣ v := by
      by_contra hdv
      rw [coeff_expand_of_not_dvd p hp.ne' G hdv,mul_zero] at hn
      exact hn rfl
    have hlu : u < p*D := by
      by_contra! hu'
      rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_le hu'),
        zero_mul] at hn
      exact hn rfl
    obtain ⟨w,rfl⟩ := hdv
    have hw : w ≤ n := by
      by_contra! hw
      have h := Nat.mul_le_mul_left p hw
      rw [Nat.mul_succ] at h
      omega
    have ht : p*(n-w)+b = u := by
      have h := Nat.mul_le_mul_left p hw
      rw [Nat.mul_sub]
      omega
    have hj : n-w < D := by
      by_contra! hj
      have h := Nat.mul_le_mul_left p hj
      omega
    let j : Fin D := ⟨n-w,hj⟩
    have hw' : n-j.val = w := by change n-(n-w) = w; omega
    have hu' : p*j.val+b = u := ht
    refine ⟨j,mem_univ j,?_,Prod.ext hu' (congrArg (p * ·) hw')⟩
    rw [heq j (Nat.sub_le _ _),hu',hw']
    exact hn
  · intro j _ hj
    exact heq j (hle j hj)

/-- The first coefficient in each residue class agrees with the corresponding
polynomial coefficient if the series has constant coefficient one. -/
theorem coeff_cartier_first (hp : 0 < p) (hb : b < p)
    (G : PowerSeries R) (Q : Polynomial R) (hg : constantCoeff G = 1) :
    coeff b ((↑Q : PowerSeries R) * expand p hp.ne' G) = Q.coeff b := by
  rw [coeff_mul,sum_eq_single_of_mem (b,0) (mem_antidiagonal.mpr (Nat.add_zero _))]
  · simp [Polynomial.coeff_coe,coeff_zero_eq_constantCoeff_apply,hg]
  · rintro ⟨u,v⟩ huv hne
    have hu : u + v = b := mem_antidiagonal.mp huv
    have hv : v ≠ 0 := by
      intro hv
      exact hne (Prod.ext (by change u = b; omega) hv)
    have hdv : ¬ p ∣ v := fun h ↦ (show v < p by omega).not_ge (Nat.le_of_dvd (by omega) h)
    exact (congrArg (_ * ·) (coeff_expand_of_not_dvd p hp.ne' G hdv)).trans (mul_zero _)

/-- Extracting any residue class from a series relation produces a relation
among bounded shifts. Its coefficients at shift zero recover the original
products in that class below degree `p`. -/
theorem seed_cartier {ι : Type} [Fintype ι] (hp : 0 < p) (hb : b < p)
    (G : ι → PowerSeries R) (Q : ι → Polynomial R)
    (hg : ∀ i, constantCoeff (G i) = 1) (hq : ∀ i, (Q i).natDegree < p*D)
    (hz : ∑ i, (↑(Q i) : PowerSeries R) * expand p hp.ne' (G i) = 0) :
    ∃ v : ι × Fin D → R,
      (∀ n, ∑ a, coeff n (X^a.2.val * G a.1) * v a = 0) ∧
      ∀ i (hD : 0 < D), v (i, ⟨0,hD⟩) =
        coeff b ((↑(Q i) : PowerSeries R) * expand p hp.ne' (G i)) := by
  refine ⟨fun a ↦ (Q a.1).coeff (p*a.2.val+b), ?_, ?_⟩
  · intro n
    have he := congrArg (coeff (p*n+b)) hz
    rw [map_sum,map_zero] at he
    rw [Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) he
    exact (coeff_cartier_product hp hb (G i) (Q i) (hq i) n).symm
  · intro i hD
    rw [coeff_cartier_first hp hb (G i) (Q i) (hg i)]
    simp

end BinomialPowerSums.LucasRelations
