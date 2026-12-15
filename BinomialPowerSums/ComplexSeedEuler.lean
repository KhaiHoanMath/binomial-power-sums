import BinomialPowerSums.SeedPropagationDescent
import BinomialPowerSums.RationalDifferentialOrder
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Complex rational differential rows in polynomial Euler normal form

Clear a common denominator and the poles arising when ordinary derivatives
are written as Euler polynomials. A monomial test at the least index of
a nonzero coefficient prevents the entire transformed row from vanishing.
The polynomial order bound and the value of the transformed operator hold
at the same time, even when its value on the chosen series is zero.
-/

namespace BinomialPowerSums.ComplexSeed

open Polynomial Finset SeedPropagation.Descent
open scoped LaurentSeries RatFunc HahnSeries PowerSeries nonZeroDivisors
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "F" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "Series" => PowerSeries ℂ

private theorem iter_deriv_monomial (k n : ℕ) :
    ((PowerSeries.derivative ℂ)^[k]) (PowerSeries.X^n : Series) =
      PowerSeries.C (n.descFactorial k : ℂ) * PowerSeries.X^(n-k) := by
  have he (P : ℂ[X]) (j : ℕ) : ((PowerSeries.derivative ℂ)^[j]) (P:Series) =
      ((Polynomial.derivative^[j] P : ℂ[X]) : Series) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,PowerSeries.derivative_coe,Function.iterate_succ_apply']
  simpa only [Polynomial.coe_pow,Polynomial.coe_X,Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.coe_mul,Polynomial.coe_C] using he (X^n) k

private theorem nonzero_action {μ : ℕ} (P : Fin μ → ℂ[X]) (hn : ∃ i, P i ≠ 0) :
    ∃ f : Series, ∑ i, (P i:Series) * ((PowerSeries.derivative ℂ)^[i.val]) f ≠ 0 := by
  classical
  let S := univ.filter (fun i => P i ≠ 0)
  obtain ⟨i,hi⟩ := hn
  have hne : S.Nonempty := ⟨i,by simpa [S] using hi⟩
  let t := S.min' hne
  have ht : P t ≠ 0 := (mem_filter.mp (S.min'_mem hne)).2
  refine ⟨PowerSeries.X^t.val,?_⟩
  rw [sum_eq_single t]
  · rw [iter_deriv_monomial,Nat.sub_self,pow_zero,mul_one,Nat.descFactorial_self]
    apply mul_ne_zero (Polynomial.coe_eq_zero_iff.not.mpr ht)
    exact (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · intro j _ hj
    by_cases hjt : j<t
    · have hz : P j = 0 := by
        by_contra h
        exact hjt.not_ge (S.min'_le j (by simpa [S] using h))
      simp [hz]
    · have hlt : t.val < j.val := (show t < j from lt_of_le_of_ne (le_of_not_gt hjt) (Ne.symm hj))
      simp [iter_deriv_monomial,Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp

/-- Finite Euler rows without a prescribed bound on the shift. -/
private def combine (u : ℕ → ℂ) : (ℕ →₀ ℂ[X]) →+ Series where
  toFun P := PowerSeries.mk fun n => ∑ i ∈ range (n+1), (P i).eval ((n-i : ℕ) : ℂ) * u (n-i)
  map_zero' := by ext n; simp
  map_add' P Q := by ext n; simp [add_mul, sum_add_distrib]

private theorem combine_output {m : ℕ} (P : ℕ →₀ ℂ[X]) (hp : ∀ i, (P i).natDegree < m) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℂ[X]), (∀ i, (Q i).natDegree < m) ∧ ∀ u, combine u P = PowerSeries.mk (output Q u) := by
  let d := P.support.sup id
  refine ⟨d, fun i => P i.val, fun i => hp i.val, fun u => ?_⟩
  ext n
  let h := fun j => if j ≤ n then (P j).eval ((n-j : ℕ) : ℂ) * u (n-j) else 0
  simp only [combine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, output]
  calc
    _ = ∑ j ∈ range (n+1), h j := by
      refine sum_congr rfl fun j hj => ?_
      exact (if_pos (mem_range_succ_iff.mp hj)).symm
    _ = ∑ j ∈ range (d+1), h j := by
      by_cases hn : n ≤ d
      · exact sum_subset (range_mono (by omega)) fun j _ hj =>
          if_neg (by simp at hj; omega)
      · symm
        apply sum_subset (range_mono (by omega))
        intro j _ hj
        have hp : P j = 0 := by
          apply Finsupp.notMem_support_iff.mp
          intro hc
          have hd : j ≤ d := Finset.le_sup (f := id) hc
          exact hj (mem_range_succ_iff.mpr hd)
        simp [h, hp]
    _ = _ := (Fin.sum_univ_eq_sum_range h _).symm

private theorem combine_term (m k : ℕ) (hk : k < m) (p : ℂ[X]) :
    ∃ P : ℕ →₀ ℂ[X], (∀ i, (P i).natDegree < m) ∧ ∀ u, combine u P =
      PowerSeries.X^m * ((p : Series) * ((PowerSeries.derivative ℂ)^[k]) (PowerSeries.mk u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hdegP, hP⟩ := hp
    obtain ⟨Q, hdegQ, hQ⟩ := hq
    refine ⟨P+Q, fun i => ?_, fun u => ?_⟩
    · rw [Finsupp.add_apply]
      exact lt_of_le_of_lt (natDegree_add_le ..) (max_lt (hdegP i) (hdegQ i))
    · rw [map_add, hP, hQ, Polynomial.coe_add, add_mul, mul_add]
  | monomial l a =>
    let i := m-k+l
    let q := C a * descPochhammer ℂ k
    refine ⟨Finsupp.single i q, fun j => ?_, fun u => ?_⟩
    · by_cases hj : j = i
      · subst j
        rw [Finsupp.single_eq_same]
        apply lt_of_le_of_lt (natDegree_mul_le ..)
        rwa [natDegree_C, descPochhammer_natDegree, zero_add]
      · rw [Finsupp.single_eq_of_ne hj, natDegree_zero]
        exact lt_of_le_of_lt (Nat.zero_le _) hk
    have hm (g : Series) : PowerSeries.X^m * (((monomial l a : ℂ[X]) : Series) * g) =
        PowerSeries.C a * (PowerSeries.X^(m+l) * g) := by
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, pow_add]
      ring
    ext n
    rw [hm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [combine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk]
    by_cases hi : i ≤ n
    · rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
      · simp only [Finsupp.single_eq_same, q, eval_mul, eval_C,
          descPochhammer_eval_eq_descFactorial]
        by_cases hn : m+l ≤ n
        · rw [if_pos hn, PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
            show n-i = (n-(m+l))+k by dsimp [i]; omega, Nat.add_descFactorial_eq_ascFactorial]
          ring
        · rw [if_neg hn, Nat.descFactorial_eq_zero_iff_lt.mpr (by dsimp [i]; omega)]
          simp
      · intro j _ hj
        simp [Finsupp.single_eq_of_ne hj]
    · rw [if_neg (by dsimp [i] at hi; omega), mul_zero]
      refine sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by have := mem_range.mp hj; omega
      simp [Finsupp.single_eq_of_ne hji]

private theorem polynomial_row {m : ℕ} (P : Fin m → ℂ[X]) (hP : ∃ i, P i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℂ[X]), Q ≠ 0 ∧ (∀ j, (Q j).natDegree < m) ∧
    ∀ u : ℕ → ℂ, PowerSeries.mk (output Q u) =
      PowerSeries.X ^ m * ∑ i, (P i : Series) *
        (((PowerSeries.derivative ℂ)^[i.val]) (PowerSeries.mk u)) := by
  choose T hd hT using fun i : Fin m => combine_term m i.val i.isLt (P i)
  have hm : 0 < m := by obtain ⟨i,_⟩ := hP; exact Nat.zero_lt_of_lt i.isLt
  have hsum (S : Finset (Fin m)) (k : ℕ) : ((∑ i ∈ S, T i) k).natDegree < m := by
    induction S using Finset.induction_on with
    | empty => simpa using hm
    | @insert i S hi ih =>
      rw [sum_insert hi, Finsupp.add_apply]
      exact lt_of_le_of_lt (natDegree_add_le ..) (max_lt (hd i k) ih)
  obtain ⟨d,Q,hdeg,hQ⟩ := combine_output _ (hsum univ)
  have he (u : ℕ → ℂ) : PowerSeries.mk (output Q u) =
      PowerSeries.X ^ m * ∑ i, (P i : Series) *
        (((PowerSeries.derivative ℂ)^[i.val]) (PowerSeries.mk u)) := by
    rw [← hQ, map_sum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => hT i u
  refine ⟨d,Q,?_,hdeg,he⟩
  intro hz
  obtain ⟨f, hf⟩ := nonzero_action P hP
  let v (n : ℕ) := PowerSeries.coeff n f
  have hv : PowerSeries.mk v = f := by ext n; simp [v]
  have hh := he v
  rw [hv, hz] at hh
  have h0 : PowerSeries.mk (output (0 : Fin (d+1) → ℂ[X]) v) = 0 := by
    ext n
    simp [output]
  rw [h0] at hh
  exact (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hf) hh.symm

/-- One denominator and one nonzero Euler operator work on all Taylor inputs. -/
theorem scaled_uniform {m : ℕ} (R : Fin m → RatFunc ℂ) (hR : ∃ i, R i ≠ 0) :
    ∃ c : RatFunc ℂ, c ≠ 0 ∧ ∃ (d : ℕ) (Q : Fin (d+1) → ℂ[X]),
      Q ≠ 0 ∧ (∀ j, (Q j).natDegree < m) ∧ ∀ u : ℕ → ℂ,
      (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.mk (output Q u)) =
        c • ∑ i, R i • (HahnSeries.ofPowerSeries ℤ ℂ)
          (((PowerSeries.derivative ℂ)^[i.val]) (PowerSeries.mk u)) := by
  obtain ⟨D,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℂ[X]) R
  choose P hP using h
  have hD := nonZeroDivisors.ne_zero D.property
  let φ := algebraMap ℂ[X] F
  let ψ := algebraMap F L
  have he (i : Fin m) : φ (P i) = φ D.val * R i := by
    simpa only [Algebra.smul_def] using hP i
  have hP' : ∃ i, P i ≠ 0 := by
    obtain ⟨i, hi⟩ := hR
    have hn := (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℂ)).mpr hD
    exact ⟨i, fun hz => mul_ne_zero hn hi (by rw [← he, hz, map_zero])⟩
  obtain ⟨d,Q,hn,hdeg,hQ⟩ := polynomial_row P hP'
  refine ⟨φ (X^m * D.val), (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℂ)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hD), d, Q, hn, hdeg, fun u => ?_⟩
  have hp (p : ℂ[X]) : HahnSeries.ofPowerSeries ℤ ℂ (p : Series) = ψ (φ p) :=
    RatFunc.coe_coe p
  have hs (z : F) (v : L) : z • v = ψ z * v := Algebra.smul_def z v
  rw [hQ, ← Polynomial.coe_X, ← Polynomial.coe_pow, map_mul, hp, map_sum]
  simp only [hs, Finset.mul_sum, map_mul, hp, he, mul_assoc]

/-- A nonzero rational differential row of length m scales to an Euler row
of order strictly less than m, with the prescribed Laurent value. -/
theorem scaled {m : ℕ} (u : ℕ → ℂ) (R : Fin m → RatFunc ℂ) (hR : ∃ i, R i ≠ 0) :
    ∃ c : RatFunc ℂ, c ≠ 0 ∧ ∃ (d : ℕ) (P : Fin (d+1) → ℂ[X]),
      P ≠ 0 ∧ (∀ j, (P j).natDegree < m) ∧
      (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.mk (SeedPropagation.Descent.output P u)) =
        c • ∑ i, R i • (HahnSeries.ofPowerSeries ℤ ℂ)
          (((PowerSeries.derivative ℂ)^[i.val]) (PowerSeries.mk u)) := by
  obtain ⟨c,hc,d,P,hP,hd,h⟩ := scaled_uniform R hR
  exact ⟨c,hc,d,P,hP,hd,h u⟩

end
end BinomialPowerSums.ComplexSeed
