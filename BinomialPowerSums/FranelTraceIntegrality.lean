import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrality from a weighted trace of two substitutions

Taking the coefficient of degree `n` gives a triangular system for the coefficients
of the unknown series. The integral coefficient matrix has even entries when
the substitutions and weights agree modulo two. Its diagonal entry at positive even
degree is exactly two, so division by two produces an integral recurrence at every
even index.
-/

open PowerSeries Finset
namespace BinomialPowerSums.Franel

noncomputable section

private theorem weighted_coeff {R : Type*} [CommRing R] (Y W A : PowerSeries R)
    (hA : A.constantCoeff = 0) (n : ℕ) :
    coeff n (W * Y.subst A) = ∑ j ∈ range (n+1), coeff j Y * coeff n (W * A^j) := by
  let P : PowerSeries R := ∑ j ∈ range (n+1), C (coeff j Y) * A^j
  have hsub (k : ℕ) (hk : k ≤ n) : coeff k (Y.subst A) = coeff k P := by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero hA)]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n+1))]
    · simp only [P,map_sum, coeff_C_mul, smul_eq_mul]
    · intro j hj
      by_contra h
      have hj' : n < j := by simpa using h
      have hz : coeff k (A ^ j) = 0 :=
        X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hA) j) k (by omega)
      exact hj (by simp [hz])
  calc
    _ = coeff n (W * P) := by
      rw [coeff_mul, coeff_mul]
      apply sum_congr rfl
      intro ij hij
      have hi := Finset.mem_antidiagonal.mp hij
      rw [hsub ij.2 (by omega)]
    _ = _ := by
      simp only [P, mul_sum, map_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm,coeff_C_mul]

private theorem weighted_diagonal (W A : PowerSeries ℤ) (hA : A.constantCoeff = 0) (n : ℕ) :
    coeff n (W * A ^ n) = W.constantCoeff * (coeff 1 A)^n := by
  obtain ⟨a, ha⟩ := X_dvd_iff.mpr hA
  have hc : coeff 1 A = a.constantCoeff := by
    rw [ha, mul_comm, ← pow_one (X : PowerSeries ℤ)]
    simp [coeff_zero_eq_constantCoeff_apply]
  rw [hc,ha,mul_pow,show W * (X ^ n * a ^ n) = (W * a^n) * X^n by ring, coeff_mul_X_pow']
  simp [coeff_zero_eq_constantCoeff_apply]

private abbrev qlift := PowerSeries.map (Int.castRingHom ℚ)
private abbrev modTwo := PowerSeries.map (Int.castRingHom (ZMod 2))

private theorem weighted_lift (Y : PowerSeries ℚ) (W A : PowerSeries ℤ)
    (hA : A.constantCoeff = 0) (n : ℕ) :
    coeff n (qlift W * Y.subst (qlift A)) =
      ∑ j ∈ range (n+1), coeff j Y * (coeff (R:=ℤ) n (W*A^j) : ℚ) := by
  rw [weighted_coeff Y (qlift W) (qlift A) (by
    change (A.constantCoeff : ℚ) = 0
    exact_mod_cast hA) n]
  apply sum_congr rfl
  intro j _
  simp [qlift,← map_pow,← map_mul,coeff_map]

private theorem even_row (W Z A D : PowerSeries ℤ) (hW : modTwo W = modTwo Z)
    (hA : modTwo A = modTwo D) (n j : ℕ) :
    2 ∣ coeff n (W*A^j) + coeff n (Z*D^j) := by
  have h : modTwo (W*A^j) = modTwo (Z*D^j) := by simp [map_mul,map_pow,hW,hA]
  have h' := congrArg (coeff n) h
  change (((coeff n (W*A^j)) : ℤ) : ZMod 2) = (coeff (R:=ℤ) n (Z*D^j) : ZMod 2) at h'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  rw [h']
  exact CharTwo.add_self_eq_zero _

/-- A two-branch trace with opposite linear terms controls the even coefficients.
The odd coefficients may be supplied by a separate recurrence. -/
theorem weighted_trace_integral (S : Subring ℚ) (Y : PowerSeries ℚ)
    (W Z A D B : PowerSeries ℤ)
    (hW : W.constantCoeff = 1) (hZ : Z.constantCoeff = 1)
    (hA : A.constantCoeff = 0) (hD : D.constantCoeff = 0) (hB : B.constantCoeff = 0)
    (ha : coeff 1 A = 1) (hd : coeff 1 D = -1) (hb : coeff 1 B = 0)
    (hwz : map (Int.castRingHom (ZMod 2)) W = map (Int.castRingHom (ZMod 2)) Z)
    (had : map (Int.castRingHom (ZMod 2)) A = map (Int.castRingHom (ZMod 2)) D)
    (ht : map (Int.castRingHom ℚ) W * Y.subst (map (Int.castRingHom ℚ) A)
      + map (Int.castRingHom ℚ) Z * Y.subst (map (Int.castRingHom ℚ) D)
      + 2 * Y.subst (map (Int.castRingHom ℚ) B) = 0)
    (h₀ : coeff 0 Y ∈ S)
    (hodd : ∀ n : ℕ, Odd n → (∀ j < n, coeff j Y ∈ S) → coeff n Y ∈ S) :
    ∀ n, coeff n Y ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hzero : n = 0
    · simpa [hzero] using h₀
    rcases Nat.even_or_odd n with he | ho
    · let Arow (j : ℕ) := coeff n (W * A^j)
      let Drow (j : ℕ) := coeff n (Z * D^j)
      let Brow (j : ℕ) := coeff n ((1 : PowerSeries ℤ) * B^j)
      let row (j : ℕ) := Arow j + Drow j + 2 * Brow j
      have div (j : ℕ) : (2 : ℤ) ∣ row j :=
        dvd_add (even_row W Z A D hwz had n j) (dvd_mul_right _ _)
      have top : row n = 2 := by
        change coeff n (W * A^n) + coeff n (Z * D^n) + 2*coeff n ((1:PowerSeries ℤ)*B^n) = _
        rw [weighted_diagonal W A hA, weighted_diagonal Z D hD, weighted_diagonal 1 B hB,
          hW,hZ,ha,hd,hb,he.neg_one_pow,one_pow,zero_pow hzero]
        norm_num
      have eqA : coeff n (qlift W * Y.subst (qlift A)) =
          ∑ j ∈ range (n+1), coeff j Y * (Arow j : ℚ) := weighted_lift Y W A hA n
      have eqD : coeff n (qlift Z * Y.subst (qlift D)) =
          ∑ j ∈ range (n+1), coeff j Y * (Drow j : ℚ) := weighted_lift Y Z D hD n
      have eqB : coeff n (Y.subst (qlift B)) =
          ∑ j ∈ range (n+1), coeff j Y * (Brow j : ℚ) := by
        simpa only [Brow, qlift, map_one, one_mul] using weighted_lift Y 1 B hB n
      have hcoeff := congrArg (coeff n) ht
      rw [two_mul, map_add, map_add, map_add, map_zero] at hcoeff
      change coeff n (qlift W * Y.subst (qlift A)) + coeff n (qlift Z * Y.subst (qlift D))
        + (coeff n (Y.subst (qlift B)) + coeff n (Y.subst (qlift B))) = 0 at hcoeff
      rw [eqA,eqD,eqB] at hcoeff
      have eqrow : ∑ j ∈ range (n+1), coeff j Y * (row j : ℚ) = 0 := by
        convert hcoeff using 1
        simp only [←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        simp only [row, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        ring
      rw [sum_range_succ,top] at eqrow
      let a (j : ℕ) : ℤ := row j / 2
      have lower : ∑ j ∈ range n, coeff j Y * (row j : ℚ) =
          2 * ∑ j ∈ range n, coeff j Y * (a j : ℚ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        have h := Int.ediv_mul_cancel (div j)
        change a j * 2 = row j at h
        have hq : (a j : ℚ) * 2 = (row j : ℚ) := by exact_mod_cast h
        rw [←hq]
        ring
      rw [lower] at eqrow
      have hy : coeff n Y = -(∑ j ∈ range n, coeff j Y * (a j : ℚ)) := by
        push_cast at eqrow
        linarith
      rw [hy]
      exact S.neg_mem (S.sum_mem (fun j hj => S.mul_mem (ih j (mem_range.mp hj)) (intCast_mem S _)))
    · exact hodd n ho ih

end
end BinomialPowerSums.Franel
