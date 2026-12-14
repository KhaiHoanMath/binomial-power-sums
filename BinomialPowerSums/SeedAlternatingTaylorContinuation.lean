import BinomialPowerSums.SeedRestoredTaylorContinuation

/-!
# The even Taylor descent of the alternating restored image

The logarithm-free alternating product space has both even and odd
`x` branches. Only its even `x` part descends through the quadratic
pullback. The normalized even pullback of that part is proved to be
exactly the span of the canonical alternating companions with
`4*j ≤ r-2`.
-/

namespace BinomialPowerSums.SeedAlternatingTaylorContinuation

open Polynomial Finset TensorChains Companions SeedFactorialContinuation
  SeedBesselProductContinuation SeedBesselCompanionContinuation SeedBesselTensorContinuation
  SeedLowerImageContinuation SeedChainKernelContinuation SeedRestoredTaylorContinuation
  SeedAlternatingProductRankContinuation SeedOddPrimitiveArithmeticContinuation
  SeedAlternatingPrimitiveContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The normalized even coefficient pullback used for the alternating
generating function. -/
def evenPullback : LogSeries ℚ →ₗ[ℚ] LogSeries ℚ where
  toFun f := fun n => (-1 : ℚ)^n • f (2*n)
  map_add' f g := by funext n; exact smul_add _ _ _
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The even `x` subspace, before passing to the quadratic variable. -/
def evenXSpace : Submodule ℚ (LogSeries ℚ) where
  carrier := {f | ∀ n, f (2*n+1) = 0}
  zero_mem' := fun _ => rfl
  add_mem' hf hg n := by simp only [Pi.add_apply, hf n, hg n, add_zero]
  smul_mem' c f hf n := by simp only [Pi.smul_apply, hf n, smul_zero]

theorem evenPullback_even_primitive (r j : ℕ) :
    evenPullback (restore r (primitive r (-1 : ℚ) (2*j))) =
      constantSeries (alternatingCompanion r j) := by
  funext n
  exact restore_alternating_primitive r j n

theorem evenPullback_odd_primitive (r j : ℕ) :
    evenPullback (restore r (primitive r (-1 : ℚ) (2*j+1))) = 0 := by
  funext n
  change (-1 : ℚ)^n • restore r (primitive r (-1 : ℚ) (2*j+1)) (2*n) = 0
  have h := restore_primitive_eq_row r (-1) (2*j+1) (2*n)
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [h]
  change (-1 : ℚ)^n • C ((-1 : ℚ)^(2*j+1) * oddSignedCompanion r j (2*n)) = 0
  rw [oddSignedCompanion_even_row, mul_zero, C_0, smul_zero]

/-- Even parameter degrees vanish on odd signed row indices. -/
theorem even_signed_coefficient_odd_row (r j n : ℕ) :
    PowerSeries.coeff (2*j) (row (-1) r (2*n+1) reciprocalWeight) = 0 := by
  have h := row_reflection (-1) (by norm_num) r (2*n+1) reciprocalWeight
  have hsign : (-1 : ℤ)^(2*n+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hsign] at h
  have hc := congrArg (PowerSeries.coeff (2*j)) h
  simp only [PowerSeries.coeff_rescale, Int.cast_neg, Int.cast_one, neg_one_mul,
    map_neg, pow_mul, neg_one_sq, one_pow, one_mul] at hc
  linarith

theorem even_primitive_mem_evenXSpace (r j : ℕ) :
    restore r (primitive r (-1 : ℚ) (2*j)) ∈ evenXSpace := by
  intro n
  have h := restore_primitive_eq_row r (-1) (2*j) (2*n+1)
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [h, even_signed_coefficient_odd_row, mul_zero, C_0]

/-- The actual even, log-free part after normalized quadratic descent. -/
def alternatingTaylorDescent (r : ℕ) : Submodule ℚ (LogSeries ℚ) :=
  (restoredAlternatingProductSpace r ⊓ (logLinear.ker ⊓ evenXSpace)).map evenPullback

theorem mem_alternatingTaylorDescent_iff (r : ℕ) (f : LogSeries ℚ) :
    f ∈ alternatingTaylorDescent r ↔
      ∃ g : LogSeries ℚ, g ∈ restoredAlternatingProductSpace r ∧
        logDerivative g = 0 ∧ (∀ n, g (2*n+1) = 0) ∧ evenPullback g = f := by
  constructor
  · rintro ⟨g, ⟨hg, hd, he⟩, hgf⟩
    exact ⟨g, hg, hd, he, hgf⟩
  · rintro ⟨g, hg, hd, he, hgf⟩
    exact ⟨g, ⟨hg, hd, he⟩, hgf⟩

/-- The even Taylor descent is exactly the canonical alternating
companion span; odd primitive branches are explicitly excluded. -/
theorem alternatingTaylorDescent_eq_span (s : ℕ) :
    alternatingTaylorDescent (s+1) = Submodule.span ℚ
      (Set.range (fun j : Fin ((s+3)/4) => constantSeries (alternatingCompanion (s+1) j.val))) := by
  let r := s+1
  let W := Submodule.span ℚ
    (Set.range (fun j : Fin ((r+2)/4) => constantSeries (alternatingCompanion r j.val)))
  have hproj : Submodule.span ℚ (Set.range (fun j : AlternatingBottom r =>
      restore r (primitive r (-1 : ℚ) j.val.val))) ≤ W.comap evenPullback := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change evenPullback (restore r (primitive r (-1 : ℚ) j.val.val)) ∈ W
    have hj := j.prop
    dsimp [remainingHeights, len] at hj
    by_cases he : Even j.val.val
    · have hp := Nat.even_iff.mp he
      have hbound : j.val.val/2 < (r+2)/4 := by omega
      rw [show j.val.val = 2*(j.val.val/2) by omega, evenPullback_even_primitive]
      exact Submodule.subset_span ⟨⟨j.val.val/2, hbound⟩, rfl⟩
    · have hp : j.val.val % 2 ≠ 0 := by simpa only [Nat.even_iff] using he
      have hm := Nat.mod_two_eq_zero_or_one j.val.val
      rw [show j.val.val = 2*(j.val.val/2)+1 by omega, evenPullback_odd_primitive]
      exact Submodule.zero_mem W
  apply le_antisymm
  · rintro _ ⟨g, ⟨hg, hd, _⟩, rfl⟩
    exact hproj ((alternating_log_free_iff s g).mp ⟨hg, hd⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj := j.isLt
    let k : Fin r := ⟨2*j.val, by dsimp [r] at *; omega⟩
    have hk : 0 < remainingHeights r r k := by
      dsimp [remainingHeights, len, k, r]
      omega
    have hmem : restore r (primitive r (-1 : ℚ) (2*j.val)) ∈
        Submodule.span ℚ (Set.range (fun a : AlternatingBottom r =>
          restore r (primitive r (-1 : ℚ) a.val.val))) :=
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨hspace, hlog⟩ := (alternating_log_free_iff s _).mpr hmem
    refine ⟨restore r (primitive r (-1 : ℚ) (2*j.val)),
      ⟨hspace, hlog, even_primitive_mem_evenXSpace r j.val⟩, ?_⟩
    exact evenPullback_even_primitive r j.val

/-- Exact canonical companion criterion for Taylor series in the
quadratically descended alternating product image. -/
theorem alternating_taylor_iff (s : ℕ) (u : ℕ → ℚ) :
    constantSeries u ∈ alternatingTaylorDescent (s+1) ↔
      ∃ c : Fin ((s+3)/4) → ℚ,
        ∀ n, u n = ∑ j, c j * alternatingCompanion (s+1) j.val n := by
  rw [alternatingTaylorDescent_eq_span, constantSeries_mem_span_iff]

end
end BinomialPowerSums.SeedAlternatingTaylorContinuation
