import BinomialPowerSums.SeedLinearTransfer
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Integral

/-! # Descent of a polynomial relation for an integral series

Clear the rational-function denominators of a complex relation in the
Laurent series field. With bounds on the two degrees fixed, comparison
of power series coefficients gives a system of integer linear equations
in finitely many unknowns. A nonzero coordinate of a complex solution
can be kept nonzero in an integral solution by linear transfer.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Polynomial
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem complex_relation (g : ℂ⟦X⟧)
    (h : IsAlgebraic (RatFunc ℂ) (g : LaurentSeries ℂ)) :
    ∃ d : ℕ, ∃ P : Fin (d+1) → Polynomial ℂ, (∃ i, P i ≠ 0) ∧
      ∑ i, (P i : ℂ⟦X⟧) * g ^ i.val = 0 := by
  have hx := (IsFractionRing.isAlgebraic_iff (Polynomial ℂ) (RatFunc ℂ)
    (LaurentSeries ℂ)).mpr h
  obtain ⟨P,hne,hp⟩ := hx
  refine ⟨P.natDegree, fun i => P.coeff i.val, ⟨Fin.last _, ?_⟩, ?_⟩
  · exact leadingCoeff_ne_zero.mpr hne
  rw [Fin.sum_univ_eq_sum_range (fun i => (P.coeff i : ℂ⟦X⟧) * g^i)]
  apply IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)
  rw [map_zero, map_sum, ← hp, aeval_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [map_mul, map_pow, Algebra.smul_def,
    IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
  exact congrArg (fun z : LaurentSeries ℂ => z * (g : LaurentSeries ℂ)^i)
    (RatFunc.coe_coe (P.coeff i))

private theorem integer_vector {S : Type} [Fintype S] (A : ℕ → S → ℤ)
    (x : S → ℂ) (hx : ∃ i, x i ≠ 0) (hk : ∀ n, ∑ i, (A n i : ℂ) * x i = 0) :
    ∃ v : S → ℤ, (∃ i, v i ≠ 0) ∧ ∀ n, ∑ i, A n i * v i = 0 := by
  classical
  obtain ⟨j,hj⟩ := hx
  by_contra h
  let w : S → ℤ := fun i => if i = j then 1 else 0
  have ht (v : S → ℤ) (hv : ∀ n, ∑ i, A n i * v i = 0) : ∑ i, w i * v i = 0 := by
    have hz : v j = 0 := by
      by_contra hn
      exact h ⟨v,⟨j,hn⟩,hv⟩
    simp [w,hz]
  exact hj (by simpa [w] using linear_complex_int A w ht x hk)

section
variable {R : Type} [CommRing R] {d D : ℕ}

def columns (v : Fin (d+1) × Fin D → R) (i : Fin (d+1)) : R[X] :=
  ∑ j : Fin D, C (v (i,j)) * X ^ j.val

theorem columns_coeff (v : Fin (d+1) × Fin D → R) (i : Fin (d+1)) (j : Fin D) :
    (columns v i).coeff j.val = v (i,j) := by
  rw [columns, finsetSum_coeff, sum_eq_single_of_mem j (mem_univ j)]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro k _ hne
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hne (Fin.ext h.symm)), mul_zero]

private theorem columns_of_coeff (P : Fin (d+1) → R[X]) (h : ∀ i, (P i).natDegree < D) :
    columns (fun t : Fin (d+1) × Fin D => (P t.1).coeff t.2.val) = P := by
  funext i
  rw [columns, Fin.sum_univ_eq_sum_range (fun j => C ((P i).coeff j) * X^j)]
  exact ((P i).as_sum_range_C_mul_X_pow' (h i)).symm

theorem columns_series (g : ℕ → R⟦X⟧) (v : Fin (d+1) × Fin D → R) (n : ℕ) :
    PowerSeries.coeff n (∑ i, (columns v i : R⟦X⟧) * g i.val) =
      ∑ t : Fin (d+1) × Fin D,
        PowerSeries.coeff n (PowerSeries.X ^ t.2.val * g t.1.val) * v t := by
  rw [map_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [columns, ← coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro j _
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X,
    mul_assoc, PowerSeries.coeff_C_mul, mul_comm]


theorem columns_equation (g : R⟦X⟧) (v : Fin (d+1) × Fin D → R) (n : ℕ) :
    PowerSeries.coeff n (∑ i, (columns v i : R⟦X⟧) * g ^ i.val) =
      ∑ t : Fin (d+1) × Fin D,
        PowerSeries.coeff n (PowerSeries.X ^ t.2.val * g ^ t.1.val) * v t :=
  columns_series (fun n ↦ g ^ n) v n

end

/-- Algebraicity of the image in complex Laurent series implies a
nontrivial polynomial relation over the integral polynomial ring. -/
theorem descend (f : ℤ⟦X⟧)
    (h : IsAlgebraic (RatFunc ℂ)
      ((PowerSeries.map (Int.castRingHom ℂ) f : ℂ⟦X⟧) : LaurentSeries ℂ)) :
    ∃ d : ℕ, ∃ P : Fin (d+1) → Polynomial ℤ, (∃ i, P i ≠ 0) ∧
      ∑ i, (P i : ℤ⟦X⟧) * f ^ i.val = 0 := by
  obtain ⟨d,P,⟨i,hi⟩,hp⟩ := complex_relation _ h
  let D := univ.sup (fun j => (P j).natDegree) + 1
  have hd (j) : (P j).natDegree < D :=
    Nat.lt_succ_of_le (le_sup (f:=fun k => (P k).natDegree) (mem_univ j))
  let x (t : Fin (d+1) × Fin D) := (P t.1).coeff t.2.val
  let A (n : ℕ) (t : Fin (d+1) × Fin D) :=
    PowerSeries.coeff n (PowerSeries.X ^ t.2.val * f ^ t.1.val)
  have hx : ∃ t, x t ≠ 0 :=
    ⟨(i,⟨(P i).natDegree,hd i⟩),leadingCoeff_ne_zero.mpr hi⟩
  have hk (n : ℕ) : ∑ t, (A n t : ℂ) * x t = 0 := by
    have hc := congrArg (PowerSeries.coeff n) hp
    rw [← columns_of_coeff P hd, columns_equation, map_zero] at hc
    refine Eq.trans ?_ hc
    apply sum_congr rfl
    intro t _
    have he := PowerSeries.coeff_map (Int.castRingHom ℂ) n
      (PowerSeries.X ^ t.2.val * f ^ t.1.val)
    rw [map_mul, map_pow, PowerSeries.map_X, map_pow] at he
    exact congrArg (· * x t) he.symm
  obtain ⟨v,⟨⟨j,k⟩,hjk⟩,hv⟩ := integer_vector A x hx hk
  refine ⟨d,columns v,⟨j,?_⟩,?_⟩
  · intro hz
    apply hjk
    rw [← columns_coeff v j k, hz, coeff_zero]
  · ext n
    rw [columns_equation, map_zero]
    exact hv n

end
end BinomialPowerSums.LucasRelations
