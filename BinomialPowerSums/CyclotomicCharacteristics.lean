import BinomialPowerSums.CyclotomicOrders

/-! # Characteristic polynomials of the alternating cyclotomic families -/

namespace BinomialPowerSums

open Polynomial Finset Filter Topology Spectra Characteristic Moment

/-- Rational coordinates detect all complex linear relations after the
coefficients are recombined in a basis. -/
private theorem vanishing_of_projections {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (h : ∀ φ : Module.Dual ℚ ℂ, ∑ j, ((φ (a j):ℚ):ℂ)*b j = 0) :
    ∑ j, a j * b j = 0 := by
  classical
  let B := Module.Free.chooseBasis ℚ ℂ
  let S := univ.biUnion (fun j ↦ (B.repr (a j)).support)
  have hex (j : ι) : a j = ∑ k ∈ S, ((B.coord k (a j):ℚ):ℂ) * B k := by
    have hs : (B.repr (a j)).support ⊆ S := subset_biUnion_of_mem (fun t ↦ (B.repr (a t)).support) (mem_univ j)
    have he := Finsupp.linearCombination_apply_of_mem_supported ℚ (v := B) (l := B.repr (a j)) hs
    simpa [B.linearCombination_repr, B.coord_apply, Algebra.smul_def] using he
  calc
    _ = ∑ j, ∑ k ∈ S, B k * (((B.coord k (a j):ℚ):ℂ)*b j) := by
      apply sum_congr rfl
      intro j _
      conv_lhs => rw [hex j, sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ k ∈ S, B k * (∑ j, ((B.coord k (a j):ℚ):ℂ)*b j) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := sum_eq_zero fun k _ ↦ by rw [h (B.coord k), mul_zero]

/-- Every complex recurrence vanishes on the complete primitive orbit of the
dominant root. This concerns the original recurrence coefficients. -/
theorem alternating_primitive_characteristic_root {r M D : ℕ} (hr : 2 ≤ r)
    (P : Fin (M+1) → ℂ[X]) (hd : ∀ j, (P j).natDegree ≤ D)
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ j, (P j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0)
    (k : ℕ) (hk : (2*r).Coprime (2*k+1)) :
    (leadingColumn P D).IsRoot (alternatingValue r k : ℂ) := by
  simp only [IsRoot, leadingColumn, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply vanishing_of_projections
  intro φ
  have h := projected_ratio_root P hd φ hrec (by simpa using (alternating_ratio_limit hr).ofReal)
    (Eventually.of_forall fun n ↦ (TorusSymbol.alternating_pos hr n).ne')
  have hc := alternating_conjugate_root (by omega : 0 < r) h k hk
  simpa [aeval_def, eval₂_finsetSum] using hc

/-- For a width-`r/2` recurrence, if all representative phases are primitive,
its leading column is exactly a scalar times the manuscript's characteristic
polynomial. -/
theorem alternating_characteristic_of_coprime {r D : ℕ} (hr : 2 ≤ r)
    (hcop : ∀ k : Fin (r/2), (2*r).Coprime (2*k.val+1))
    (P : Fin (r/2+1) → ℂ[X]) (hd : ∀ j, (P j).natDegree ≤ D)
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ j, (P j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0) :
    leadingColumn P D = C (leadingColumn P D).leadingCoeff *
      ∏ k : Fin (r/2), (X - C (alternatingValue r k : ℂ)) := by
  classical
  let H := ∏ k : Fin (r/2), (X - C (alternatingValue r k : ℂ))
  let L := leadingColumn P D
  have hH : H.Monic := monic_prod_X_sub_C _ _
  have hdeg : H.natDegree = r/2 := by simp [H]
  have hL : L.natDegree ≤ r/2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [L, leadingColumn, finsetSum_coeff, coeff_C_mul_X_pow]
    apply sum_eq_zero
    intro j _
    simp [show i ≠ j.val from by have := j.isLt; omega]
  have hdiv : H ∣ L := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C
    (Complex.ofReal_injective.comp (alternating_strictAnti r).injective))
    (fun j ↦ dvd_iff_isRoot.mpr (alternating_primitive_characteristic_root hr P hd hrec _ (hcop j)))
  obtain ⟨q,hq⟩ := hdiv
  change L = C L.leadingCoeff * H
  by_cases hz : q = 0
  · simp [hq, hz]
  have hdq := natDegree_mul hH.ne_zero hz
  rw [← hq, hdeg] at hdq
  have hqC := eq_C_of_natDegree_le_zero (show q.natDegree ≤ 0 by omega)
  rw [hq, hqC]
  simp [hH.leadingCoeff, mul_comm]

end BinomialPowerSums
