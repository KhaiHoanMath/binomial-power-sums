import BinomialPowerSums.SeedBesselCompanionContinuation
import BinomialPowerSums.SeedBesselTensorContinuation
import BinomialPowerSums.SeedLowerImageContinuation
import BinomialPowerSums.SeedOddPrimitiveArithmeticContinuation
import BinomialPowerSums.AlternatingShiftedLifting

/-!
# Independent alternating primitive products of both parities

The even pullback detects the even primitive products through the
actual alternating companions. It kills all odd primitive products.
The latter are independently detected by the odd signed deformation
rows. Combining these two observations treats every primitive chain
surviving the `r`th tensor lowering power, including the odd branches
of the quadratic pullback.
-/

namespace BinomialPowerSums.SeedAlternatingPrimitiveContinuation

set_option backward.isDefEq.respectTransparency false

open Polynomial Finset Companions TensorChains SeedFactorialContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation SeedBesselCompanionContinuation
  SeedBesselTensorContinuation SeedLowerImageContinuation SeedOddPrimitiveArithmeticContinuation
noncomputable section

/-- Odd signed coefficients vanish on the even row indices. -/
theorem oddSignedCompanion_even_row (r j n : ℕ) :
    oddSignedCompanion r j (2*n) = 0 := by
  apply odd_coeff_eq_zero
  have h := row_reflection (-1) (by norm_num) r (2*n) reciprocalWeight
  have hsign : (-1 : ℤ)^(2*n) = 1 := by rw [pow_mul]; norm_num
  simpa only [hsign, Int.cast_one, one_mul] using h

/-- Factorial restoration followed by a coefficient-germ observation. -/
def restoredGerm (r : ℕ) : LogSeries ℚ →ₗ[ℚ]
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ where
  toFun f := ((fun n => ((restore r f n).coeff 0 : ℂ)) :
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ)
  map_add' f g := by
    rw [← Filter.Germ.coe_add]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun n => by
      simp only [restore, Pi.add_apply, map_add, coeff_add, Rat.cast_add]
  map_smul' c f := by
    rw [← Filter.Germ.coe_smul]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun n => by
      simp only [restore, Pi.smul_apply, map_smul, coeff_smul, smul_eq_mul,
        Rat.cast_mul, Rat.smul_def, RingHom.id_apply]

/-- The even pullback with the standard alternating normalization. -/
def evenRestoredGerm (r : ℕ) : LogSeries ℚ →ₗ[ℚ]
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ where
  toFun f := ((fun n => ((-1 : ℂ)^n * ((restore r f (2*n)).coeff 0 : ℂ))) :
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ)
  map_add' f g := by
    rw [← Filter.Germ.coe_add]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun n => by
      simp only [restore, Pi.add_apply, map_add, coeff_add, Rat.cast_add, mul_add]
  map_smul' c f := by
    rw [← Filter.Germ.coe_smul]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun n => by
      simp only [restore, Pi.smul_apply, map_smul, coeff_smul, smul_eq_mul,
        Rat.cast_mul, Rat.smul_def, RingHom.id_apply]
      ring

theorem evenRestoredGerm_even_primitive (r j : ℕ) :
    evenRestoredGerm r (primitive r (-1 : ℚ) (2*j)) =
      ((fun n => (alternatingCompanion r j n : ℂ)) :
        Filter.Germ (Filter.atTop : Filter ℕ) ℂ) := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n => by
    change (-1 : ℂ)^n * ((restore r (primitive r (-1 : ℚ) (2*j)) (2*n)).coeff 0 : ℂ) = _
    have h := congrArg (fun p : ℚ[X] => (p.coeff 0 : ℂ))
      (restore_alternating_primitive r j n)
    simpa only [coeff_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, coeff_C_zero] using h

theorem restoredGerm_odd_primitive (r j : ℕ) :
    restoredGerm r (primitive r (-1 : ℚ) (2*j+1)) =
      -((fun n => (oddSignedCompanion r j n : ℂ)) :
        Filter.Germ (Filter.atTop : Filter ℕ) ℂ) := by
  rw [← Filter.Germ.coe_neg]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n => by
    change ((restore r (primitive r (-1 : ℚ) (2*j+1)) n).coeff 0 : ℂ) = _
    have h := restore_primitive_eq_row r (-1) (2*j+1) n
    simp only [Int.cast_neg, Int.cast_one] at h
    rw [h, coeff_C_zero]
    change (((-1 : ℚ)^(2*j+1) * oddSignedCompanion r j n : ℚ) : ℂ) = _
    rw [pow_succ, pow_mul]
    norm_num

theorem evenRestoredGerm_odd_primitive (r j : ℕ) :
    evenRestoredGerm r (primitive r (-1 : ℚ) (2*j+1)) = 0 := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n => by
    change (-1 : ℂ)^n * ((restore r (primitive r (-1 : ℚ) (2*j+1)) (2*n)).coeff 0 : ℂ) = 0
    have h := restore_primitive_eq_row r (-1) (2*j+1) (2*n)
    simp only [Int.cast_neg, Int.cast_one] at h
    rw [h, coeff_C_zero]
    change (-1 : ℂ)^n *
      (((-1 : ℚ)^(2*j+1) * oddSignedCompanion r j (2*n) : ℚ) : ℂ) = 0
    rw [oddSignedCompanion_even_row]
    simp

/-- The two parity classes are jointly independent; the odd family
may be any finite size. -/
theorem mixed_primitives_linearIndependent (s q : ℕ) :
    LinearIndependent ℚ (Sum.elim
      (fun j : Fin ((s+1)/2) => primitive (s+1) (-1 : ℚ) (2*j.val))
      (fun j : Fin q => primitive (s+1) (-1 : ℚ) (2*j.val+1))) := by
  let E := evenRestoredGerm (s+1)
  let f (j : Fin ((s+1)/2)) := primitive (s+1) (-1 : ℚ) (2*j.val)
  let g (j : Fin q) := primitive (s+1) (-1 : ℚ) (2*j.val+1)
  have he : LinearIndependent ℚ (E ∘ f) := by
    simpa only [E, f, Function.comp_def, evenRestoredGerm_even_primitive] using
      (alternatingCompanion_linearIndependent s).restrict_scalars' ℚ
  have hg : LinearIndependent ℚ g := by
    apply LinearIndependent.of_comp (f := restoredGerm (s+1))
    have hn := ((oddSignedCompanion_linearIndependent s q).restrict_scalars' ℚ).neg
    change LinearIndependent ℚ (fun j : Fin q =>
      -((fun n => (oddSignedCompanion (s+1) j.val n : ℂ)) :
        Filter.Germ (Filter.atTop : Filter ℕ) ℂ)) at hn
    simpa only [g, Function.comp_def, restoredGerm_odd_primitive] using hn
  have hker : Submodule.span ℚ (Set.range g) ≤ E.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact evenRestoredGerm_odd_primitive (s+1) j.val
  exact (LinearIndependent.of_comp E he).sum_type hg
    ((Submodule.range_ker_disjoint he).mono_right hker)

/-- All primitive images needed on the `r`th lowering image are
independent, for every positive exponent and both parities. -/
theorem alternating_surviving_images_linearIndependent (s : ℕ) :
    LinearIndependent ℚ (fun j : SurvivingIndex (s+1) (s+1) =>
      productMap (s+1) (-1 : ℚ) (bottom ℚ j.val)) := by
  let index (j : SurvivingIndex (s+1) (s+1)) : Fin ((s+1)/2) ⊕ Fin (s+1) :=
    if h : Even j.val.val then
      Sum.inl ⟨j.val.val/2, by
        have hj := j.prop
        dsimp [len] at hj
        have hfin := j.val.isLt
        omega⟩
    else Sum.inr ⟨j.val.val/2, (Nat.div_le_self _ _).trans_lt j.val.isLt⟩
  let decode : Fin ((s+1)/2) ⊕ Fin (s+1) → ℕ :=
    Sum.elim (fun k => 2*k.val) (fun k => 2*k.val+1)
  have hd (j : SurvivingIndex (s+1) (s+1)) : decode (index j) = j.val.val := by
    by_cases h : Even j.val.val
    · have hh := Nat.even_iff.mp h
      simp only [index, dif_pos h, decode, Sum.elim_inl]
      omega
    · have hh : j.val.val % 2 ≠ 0 := by simpa only [Nat.even_iff] using h
      have hm := Nat.mod_two_eq_zero_or_one j.val.val
      simp only [index, dif_neg h, decode, Sum.elim_inr]
      omega
  have hi : Function.Injective index := by
    intro j k heq
    apply Subtype.ext
    apply Fin.ext
    exact (hd j).symm.trans ((congrArg decode heq).trans (hd k))
  have heq (j : SurvivingIndex (s+1) (s+1)) :
      Sum.elim
        (fun k : Fin ((s+1)/2) => primitive (s+1) (-1 : ℚ) (2*k.val))
        (fun k : Fin (s+1) => primitive (s+1) (-1 : ℚ) (2*k.val+1))
        (index j) = productMap (s+1) (-1 : ℚ) (bottom ℚ j.val) := by
    rw [productMap_bottom, ← hd j]
    rcases index j with k | k <;> rfl
  simpa only [Function.comp_def, heq] using
    (mixed_primitives_linearIndependent s (s+1)).comp index hi

end
end BinomialPowerSums.SeedAlternatingPrimitiveContinuation
