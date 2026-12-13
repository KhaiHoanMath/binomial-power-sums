import BinomialPowerSums.HigherJetFractionBound
import BinomialPowerSums.SeedPairCriterion

/-!
# Algebraic quotients of higher derivatives of Lucas series

An algebraic quotient of two derivatives is rational when the denominator
is the derivative of lower order and has nonzero constant coefficient.
The proof keeps all reductions inside actual power-series rings. A
bounded-degree modular numerator is lifted by finite-dimensional linear
transfer, with no choice of a uniformly integral inverse series.
-/

namespace BinomialPowerSums.LucasRelations

open Finset Polynomial Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem integer_vector_coordinate {S : Type} [Fintype S]
    (A : ℕ → S → ℤ) (x : S → ℂ) (j : S) (hx : x j ≠ 0)
    (hk : ∀ n, ∑ i, (A n i : ℂ) * x i = 0) :
    ∃ v : S → ℤ, v j ≠ 0 ∧ ∀ n, ∑ i, A n i * v i = 0 := by
  classical
  by_contra h
  let w : S → ℤ := fun i => if i = j then 1 else 0
  have ht (v : S → ℤ) (hv : ∀ n, ∑ i, A n i * v i = 0) : ∑ i, w i * v i = 0 := by
    have hz : v j = 0 := by
      by_contra hn
      exact h ⟨v,hn,hv⟩
    simp [w,hz]
  exact hx (by simpa [w] using linear_complex_int A w ht x hk)

private theorem quotient_complex_relation (f g : ℤ⟦X⟧)
    (hf : complexSeries f ≠ 0)
    (ha : IsAlgebraic (RatFunc ℂ) (complexSeries g / complexSeries f)) :
    ∃ d : ℕ, ∃ P : Fin (d+1) → ℂ[X], P (Fin.last d) ≠ 0 ∧
      ∑ i, (P i : ℂ⟦X⟧) *
        (PowerSeries.map (Int.castRingHom ℂ) g)^i.val *
        (PowerSeries.map (Int.castRingHom ℂ) f)^(d-i.val) = 0 := by
  have hx := (IsFractionRing.isAlgebraic_iff (Polynomial ℂ) (RatFunc ℂ)
    (LaurentSeries ℂ)).mpr ha
  obtain ⟨P,hne,hP⟩ := hx
  let d := P.natDegree
  refine ⟨d,fun i => P.coeff i.val,leadingCoeff_ne_zero.mpr hne,?_⟩
  apply IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)
  rw [map_zero,map_sum]
  have he : ∑ i : Fin (d+1),
      (algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (P.coeff i.val)) *
        (complexSeries g / complexSeries f)^i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun n =>
      (algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (P.coeff n)) *
        (complexSeries g / complexSeries f)^n)]
    simpa only [aeval_eq_sum_range,Algebra.smul_def,d] using hP
  have hmul := congrArg (fun x : LaurentSeries ℂ => x * complexSeries f ^ d) he
  rw [zero_mul,Finset.sum_mul] at hmul
  refine Eq.trans (sum_congr rfl ?_) hmul
  intro i _
  simp only [map_mul,map_pow]
  have hc (p : ℂ[X]) :
      algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) (p : ℂ⟦X⟧) =
        algebraMap (Polynomial ℂ) (LaurentSeries ℂ) p := rfl
  rw [hc]
  change _ * complexSeries g ^ i.val * complexSeries f ^ (d-i.val) = _
  have hd : complexSeries f ^ d =
      complexSeries f ^ i.val * complexSeries f ^ (d-i.val) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [hd,div_pow]
  field_simp [hf]

/-- An algebraic quotient admits a nonzero integral homogeneous relation,
with its top coefficient kept nonzero during descent. -/
theorem quotient_integer_relation (f g : ℤ⟦X⟧)
    (hf : complexSeries f ≠ 0)
    (ha : IsAlgebraic (RatFunc ℂ) (complexSeries g / complexSeries f)) :
    ∃ d : ℕ, ∃ P : Fin (d+1) → ℤ[X], P (Fin.last d) ≠ 0 ∧
      ∑ i, (P i : ℤ⟦X⟧) * g^i.val * f^(d-i.val) = 0 := by
  obtain ⟨d,P,hP,hp⟩ := quotient_complex_relation f g hf ha
  let D := univ.sup (fun i => (P i).natDegree) + 1
  have hd (i : Fin (d+1)) : (P i).natDegree < D :=
    Nat.lt_succ_of_le (le_sup (f := fun j => (P j).natDegree) (mem_univ i))
  let x (t : Fin (d+1) × Fin D) := (P t.1).coeff t.2.val
  let A (n : ℕ) (t : Fin (d+1) × Fin D) :=
    PowerSeries.coeff n (PowerSeries.X ^ t.2.val * (g^t.1.val * f^(d-t.1.val)))
  let j : Fin (d+1) × Fin D := (Fin.last d,⟨(P (Fin.last d)).natDegree,hd _⟩)
  have hx : x j ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hc (i : Fin (d+1)) :
      columns x i = P i := by
    dsimp only [columns,x]
    rw [Fin.sum_univ_eq_sum_range (fun n => C ((P i).coeff n) * X^n)]
    exact ((P i).as_sum_range_C_mul_X_pow' (hd i)).symm
  have hk (n : ℕ) : ∑ t, (A n t : ℂ) * x t = 0 := by
    have hcoef := congrArg (PowerSeries.coeff n) hp
    simp_rw [mul_assoc,← hc] at hcoef
    rw [columns_series (fun k => (PowerSeries.map (Int.castRingHom ℂ) g)^k *
      (PowerSeries.map (Int.castRingHom ℂ) f)^(d-k)) x n,map_zero] at hcoef
    refine Eq.trans (sum_congr rfl ?_) hcoef
    intro t _
    have he := PowerSeries.coeff_map (Int.castRingHom ℂ) n
      (PowerSeries.X ^ t.2.val * (g^t.1.val * f^(d-t.1.val)))
    simp only [map_mul,map_pow,PowerSeries.map_X] at he
    exact congrArg (· * x t) he.symm
  obtain ⟨v,hv,hker⟩ := integer_vector_coordinate A x j hx hk
  refine ⟨d,columns v,?_,?_⟩
  · intro hz
    apply hv
    rw [← columns_coeff v j.1 j.2,hz,coeff_zero]
  · ext n
    simp_rw [mul_assoc]
    rw [columns_series (fun k => g^k*f^(d-k)) v n,map_zero]
    exact hker n

end
end BinomialPowerSums.LucasRelations
