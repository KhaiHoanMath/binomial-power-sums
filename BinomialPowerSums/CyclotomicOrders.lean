import BinomialPowerSums.AlternatingDominantRoot
import BinomialPowerSums.UpperBounds
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import BinomialPowerSums.RecurrenceDescent

/-! # Cyclotomic lower bounds for alternating recurrence orders

Project the coefficients of a complex recurrence onto a rational coordinate
which detects its highest nonzero column. The resulting rational polynomial
vanishes at the dominant value and hence at its cyclotomic conjugates.
-/

namespace BinomialPowerSums

open Polynomial Finset Filter Topology Spectra Characteristic Moment

/-- Any rational linear coordinate of the leading coefficients yields a
rational polynomial vanishing at the complex shift ratio. -/
theorem projected_ratio_root {u : ℕ → ℤ} {M D : ℕ} (P : Fin (M+1) → ℂ[X])
    (hdeg : ∀ j, (P j).natDegree ≤ D) (φ : Module.Dual ℚ ℂ)
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ j, (P j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0)
    {z : ℂ} (hz : Tendsto (fun n ↦ (u (n+1):ℂ)/(u n:ℂ)) atTop (𝓝 z))
    (hn : ∀ᶠ n in atTop, u n ≠ 0) :
    aeval z (∑ j, C (φ ((P j).coeff D)) * X^j.val) = 0 := by
  let Q := fun j ↦ projectPoly φ (P j)
  have hd (j : Fin (M+1)) : (Q j).natDegree ≤ D :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      simp [Q, coeff_eq_zero_of_natDegree_lt ((hdeg j).trans_lt hk)]
  let Pc := fun j : Fin (M+1) ↦ (Q j).map (algebraMap ℚ ℂ)
  have hrec' : ∀ᶠ n : ℕ in atTop, ∑ j, (Pc j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0 := by
    filter_upwards [hrec] with n h
    have he (j : Fin (M+1)) : φ ((P j).eval (n:ℂ) * (u (n+j.val):ℂ)) =
        (Q j).eval (n:ℚ) * (u (n+j.val):ℚ) := by
      dsimp [Q]
      rw [projectPoly_eval]
      simpa [Algebra.smul_def, mul_comm] using φ.map_smul ((u (n+j.val):ℚ)) ((P j).eval (n:ℂ))
    have h' := congrArg φ h
    simp only [map_sum, he, map_zero] at h'
    have hm (j : Fin (M+1)) : (Pc j).eval (n:ℂ) = ((Q j).eval (n:ℚ) : ℚ) := by
      change eval _ (map _ _) = _
      rw [eval_map, eval₂_at_natCast]
      rfl
    simp_rw [hm]
    exact_mod_cast h'
  have hroot := leadingColumn_root_of_ratio Pc (fun j ↦ (natDegree_map_le).trans (hd j))
    (fun n ↦ (u n:ℂ)) z (hn.mono fun n h ↦ by exact_mod_cast h) hrec' hz
  simpa [IsRoot, leadingColumn, Pc, Q, eval_finsetSum, aeval_def, eval₂_finsetSum] using hroot

/-- Every complex polynomial recurrence on an integer sequence produces a
nonzero rational polynomial in the limiting shift ratio. Its degree is at
most the width of the recurrence. -/
theorem rational_ratio_polynomial {u : ℕ → ℤ} {M : ℕ} (hu : HasPolynomialRecurrence (fun n ↦ (u n:ℂ)) M)
    {z : ℂ} (hz : Tendsto (fun n ↦ (u (n+1):ℂ)/(u n:ℂ)) atTop (𝓝 z))
    (hn : ∀ᶠ n in atTop, u n ≠ 0) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ M ∧ aeval z q = 0 := by
  classical
  obtain ⟨P,h0,_,N,hrec⟩ := hu
  let S := univ.filter (fun i : Fin (M+1) ↦ P i ≠ 0)
  have hS : S.Nonempty := ⟨0, by simpa [S] using h0⟩
  obtain ⟨i,hi,hD⟩ := S.exists_max_image (fun i ↦ (P i).natDegree) hS
  let D := (P i).natDegree
  have hi' : P i ≠ 0 := (mem_filter.mp hi).2
  have hc : (P i).coeff D ≠ 0 := leadingCoeff_ne_zero.mpr hi'
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hc
  let Q := fun j : Fin (M+1) ↦ projectPoly φ (P j)
  have hd (j : Fin (M+1)) : (P j).natDegree ≤ D := by
    by_cases hj : P j = 0
    · simp [hj]
    exact hD _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have Hrec : ∀ᶠ n : ℕ in atTop, ∑ j : Fin (M+1), (P j).eval (n:ℂ)*(u (n+j.val):ℂ) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Fin.sum_univ_eq_sum_range _ _).trans (hrec n hn)
  have hroot := projected_ratio_root (fun j : Fin (M+1) ↦ P j) hd φ Hrec hz hn
  let q := leadingColumn Q D
  have hcf (n : ℕ) : q.coeff n = ∑ j : Fin (M+1), if n=j.val then (Q j).coeff D else 0 := by
    simp [q, leadingColumn, finsetSum_coeff]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro heq
    have hh := hcf i.val
    rw [heq, coeff_zero] at hh
    have hs : (∑ j : Fin (M+1), if i.val=j.val then (Q j).coeff D else 0) = (Q i).coeff D := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hji; simp [show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]
      · simp
    exact hφ ((hs ▸ hh).symm)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hcf]
    exact sum_eq_zero fun j _ ↦ if_neg (by have := j.isLt; omega)
  · exact hroot

/-- Every primitive phase produces a conjugate root of the rational
polynomial at the first alternating spectral value. -/
theorem alternating_conjugate_root {r : ℕ} (hr : 0 < r) {q : ℚ[X]}
    (hq : aeval (alternatingValue r 0 : ℂ) q = 0) (j : ℕ) (hj : (2*r).Coprime (2*j+1)) :
    aeval (alternatingValue r j : ℂ) q = 0 := by
  let f : ℚ[X] := -((1+X)^(2*r))
  let p := q.comp f
  have hp (k : ℕ) : aeval (phase r^(2*k+1)) p = aeval (alternatingValue r k : ℂ) q := by
    change aeval _ (q.comp f) = _
    rw [aeval_comp]
    simp only [f, map_neg, map_pow, map_add, map_one, aeval_X, alternating_eval hr]
  have hζ : IsPrimitiveRoot (phase r) (2*r) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζ' := hζ.pow_of_coprime _ hj.symm
  have h₀ : aeval (phase r) p = 0 := by simpa using (hp 0).trans hq
  have hdiv := minpoly.dvd ℚ (phase r) h₀
  rw [← cyclotomic_eq_minpoly_rat hζ (by omega), cyclotomic_eq_minpoly_rat hζ' (by omega)] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  rw [← hp, hb, map_mul, minpoly.aeval, zero_mul]

/-- The number of primitive odd phases among the representatives is a lower
bound even when only part of the alternating spectrum lies in the orbit. -/
theorem alternating_coprime_order_bound {r m : ℕ} (hr : 2 ≤ r)
    (h : HasPolynomialRecurrence (fun n ↦ (alternating r n : ℂ)) m) :
    Fintype.card {j : Fin (r/2) // (2*r).Coprime (2*j.val+1)} ≤ m := by
  obtain ⟨q,hq,hdeg,hz⟩ := rational_ratio_polynomial h
    (by simpa using (alternating_ratio_limit hr).ofReal)
    (Eventually.of_forall fun n ↦ (TorusSymbol.alternating_pos hr n).ne')
  let I := {j : Fin (r/2) // (2*r).Coprime (2*j.val+1)}
  let values := fun j : I ↦ (alternatingValue r j.val : ℂ)
  let Q := q.map (algebraMap ℚ ℂ)
  have hf (j : I) : Q.IsRoot (values j) := (eval_map_algebraMap q _).trans
    (alternating_conjugate_root (by omega) hz j.val j.property)
  have hinj : Function.Injective values := Complex.ofReal_injective.comp
    ((alternating_strictAnti r).injective.comp Subtype.val_injective)
  have hq' : Q ≠ 0 := Polynomial.map_ne_zero hq
  have hcard : Fintype.card I ≤ Q.natDegree := by
    by_contra! hlt
    exact hq' (Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hinj hf hlt)
  exact hcard.trans (natDegree_map_le.trans hdeg)

/-- When all the representative odd indices are coprime to `2r`, the
cyclotomic orbit already gives the full alternating order. -/
theorem alternating_least_order_of_coprime {r : ℕ} (hr : 2 ≤ r)
    (hcop : ∀ j : Fin (r/2), (2*r).Coprime (2*j.val+1)) :
    HasLeastRecurrenceOrder (fun n ↦ (alternating r n : ℂ)) (r/2) := by
  have hlo (m : ℕ) (hm : HasPolynomialRecurrence (fun n ↦ (alternating r n : ℂ)) m) : r/2 ≤ m := by
    simpa only [Fintype.card_congr (Equiv.subtypeUnivEquiv hcop), Fintype.card_fin] using
      alternating_coprime_order_bound hr hm
  obtain ⟨m,hm,hrec⟩ := alternating_order_upper_bound (r := r) hr
  have hc : HasPolynomialRecurrence (fun n ↦ (alternating r n : ℂ)) m := by
    simpa using hrec.of_rational (K := ℂ)
  exact ⟨le_antisymm hm (hlo m hc) ▸ hc, fun m h ↦ hlo m h⟩

end BinomialPowerSums
