import BinomialPowerSums.SeedDescent
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Integral polynomial relations between two seeds

A dependence supplies finitely many distinct exponent pairs. Clear
the rational-function coefficients simultaneously, then transfer the
linear relation between the resulting monomials to integral polynomials.
The transfer keeps a specified nonzero coefficient polynomial nonzero.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Polynomial
open scoped PowerSeries LaurentSeries RatFunc nonZeroDivisors
noncomputable section

private theorem family_equation {R : Type} [CommRing R] {d D : ℕ}
    (F : Fin (d+1) → R⟦X⟧) (v : Fin (d+1) × Fin D → R) (n : ℕ) :
    PowerSeries.coeff n (∑ i, (columns v i : R⟦X⟧) * F i) =
      ∑ t : Fin (d+1) × Fin D,
        PowerSeries.coeff n (PowerSeries.X ^ t.2.val * F t.1) * v t := by
  rw [map_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [columns, ← coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro j _
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul, mul_comm]

/-- For a finite list of integral series, a linear relation over the
complex rational functions descends to one over the integral polynomials.
The index `i₀` specifies a term that must survive descent. -/
theorem descend_linear {d : ℕ} (F : Fin (d+1) → ℤ⟦X⟧)
    (w : Fin (d+1) → RatFunc ℂ) (i₀ : Fin (d+1)) (hw : w i₀ ≠ 0)
    (h : ∑ i, algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (w i) *
      ((PowerSeries.map (Int.castRingHom ℂ) (F i) : ℂ⟦X⟧) : LaurentSeries ℂ) = 0) :
    ∃ P : Fin (d+1) → Polynomial ℤ, P i₀ ≠ 0 ∧ ∑ i, (P i : ℤ⟦X⟧) * F i = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℂ[X]) w
  choose P hP using hb
  let ψ := algebraMap ℂ[X] (RatFunc ℂ)
  let φ := algebraMap (RatFunc ℂ) (LaurentSeries ℂ)
  have he (i) : ψ (P i) = ψ b.val * w i := by
    simpa only [Algebra.smul_def] using hP i
  have hn : P i₀ ≠ 0 := by
    have hbn : ψ b.val ≠ 0 := (map_ne_zero_iff ψ (RatFunc.algebraMap_injective ℂ)).mpr
      (nonZeroDivisors.ne_zero b.property)
    intro hz
    exact (mul_ne_zero hbn hw) (by rw [← he, hz, map_zero])
  let G (i : Fin (d+1)) := PowerSeries.map (Int.castRingHom ℂ) (F i)
  have hp : ∑ i, (P i : ℂ⟦X⟧) * G i = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    rw [map_zero, map_sum]
    calc
      _ = φ (ψ b.val) * ∑ i, φ (w i) * (G i : LaurentSeries ℂ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [map_mul, show HahnSeries.ofPowerSeries ℤ ℂ (P i : ℂ⟦X⟧) = φ (ψ (P i)) from
          RatFunc.coe_coe (P i), he, map_mul, mul_assoc]
      _ = 0 := by rw [show (∑ i, φ (w i) * (G i : LaurentSeries ℂ)) = 0 from h, mul_zero]
  let D := univ.sup (fun i => (P i).natDegree) + 1
  have hd (i) : (P i).natDegree < D :=
    Nat.lt_succ_of_le (le_sup (f:=fun j => (P j).natDegree) (mem_univ i))
  let x (t : Fin (d+1) × Fin D) := (P t.1).coeff t.2.val
  have hcolumns : columns x = P := by
    funext i
    dsimp [columns, x]
    rw [Fin.sum_univ_eq_sum_range (fun j => C ((P i).coeff j) * X^j)]
    exact ((P i).as_sum_range_C_mul_X_pow' (hd i)).symm
  let A (n : ℕ) (t : Fin (d+1) × Fin D) :=
    PowerSeries.coeff n (PowerSeries.X ^ t.2.val * F t.1)
  have hk (n : ℕ) : ∑ t, (A n t : ℂ) * x t = 0 := by
    have hc := congrArg (PowerSeries.coeff n) hp
    rw [← hcolumns, family_equation, map_zero] at hc
    refine Eq.trans ?_ hc
    apply sum_congr rfl
    intro t _
    have ht := PowerSeries.coeff_map (Int.castRingHom ℂ) n
      (PowerSeries.X ^ t.2.val * F t.1)
    rw [map_mul, map_pow, PowerSeries.map_X] at ht
    exact congrArg (· * x t) ht.symm
  let j₀ : Fin D := ⟨(P i₀).natDegree, hd i₀⟩
  let u (t : Fin (d+1) × Fin D) : ℤ := if t = (i₀,j₀) then 1 else 0
  by_contra hno
  have ht (v : Fin (d+1) × Fin D → ℤ) (hv : ∀ n, ∑ t, A n t * v t = 0) :
      ∑ t, u t * v t = 0 := by
    have hz : columns v i₀ = 0 := by
      by_contra hne
      apply hno
      refine ⟨columns v,hne,?_⟩
      ext n
      rw [family_equation, map_zero]
      exact hv n
    have h₀ : v (i₀,j₀) = 0 := by rw [← columns_coeff v i₀ j₀, hz, coeff_zero]
    simpa [u] using h₀
  have hx : x (i₀,j₀) ≠ 0 := leadingCoeff_ne_zero.mpr hn
  exact hx (by simpa [u] using linear_complex_int A u ht x hk)

/-- A polynomial dependence in the Laurent series field gives a
nonzero integral relation among pairwise distinct monomials in the two
original power series. -/
theorem descend_pair (f g : ℤ⟦X⟧) (h : ¬ AlgebraicIndependent (RatFunc ℂ)
    ![((PowerSeries.map (Int.castRingHom ℂ) f : ℂ⟦X⟧) : LaurentSeries ℂ),
      ((PowerSeries.map (Int.castRingHom ℂ) g : ℂ⟦X⟧) : LaurentSeries ℂ)]) :
    ∃ d : ℕ, ∃ e : Fin (d+1) → ℕ × ℕ, Function.Injective e ∧
      ∃ P : Fin (d+1) → Polynomial ℤ, (∃ i, P i ≠ 0) ∧
        ∑ i, (P i : ℤ⟦X⟧) * (f^(e i).1 * g^(e i).2) = 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨Q,hQ,hn⟩ := h
  let S := Q.support
  have hs : 0 < S.card := card_pos.mpr (MvPolynomial.support_nonempty.mpr hn)
  let d := S.card - 1
  let σ : Fin (d+1) ≃ S :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans (Nat.sub_add_cancel hs).symm)).symm
  let E (i : Fin (d+1)) := (σ i).val
  let e (i : Fin (d+1)) := (E i 0, E i 1)
  have hi : Function.Injective e := by
    intro i j he
    apply σ.injective
    apply Subtype.ext
    ext k
    fin_cases k
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  let w (i : Fin (d+1)) := Q.coeff (E i)
  have hw : w 0 ≠ 0 := MvPolynomial.mem_support_iff.mp (σ 0).property
  let F (i : Fin (d+1)) := f^(e i).1 * g^(e i).2
  let y : Fin 2 → LaurentSeries ℂ :=
    ![((PowerSeries.map (Int.castRingHom ℂ) f : ℂ⟦X⟧) : LaurentSeries ℂ),
      ((PowerSeries.map (Int.castRingHom ℂ) g : ℂ⟦X⟧) : LaurentSeries ℂ)]
  let B (s : Fin 2 →₀ ℕ) :=
    algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (Q.coeff s) * ∏ i : Fin 2, y i ^ s i
  have he : ∑ i, B (E i) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hQ
    exact (σ.sum_comp (fun s : S => B s.val)).trans ((sum_attach S B).trans hQ)
  have ht : ∑ i, algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (w i) *
      ((PowerSeries.map (Int.castRingHom ℂ) (F i) : ℂ⟦X⟧) : LaurentSeries ℂ) = 0 := by
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro i _
    unfold B F
    rw [Fin.prod_univ_two]
    simp only [map_mul, map_pow]
    rfl
  obtain ⟨P,hP,hz⟩ := descend_linear F w 0 hw ht
  exact ⟨d,e,hi,P,⟨0,hP⟩,hz⟩

end
end BinomialPowerSums.LucasRelations
