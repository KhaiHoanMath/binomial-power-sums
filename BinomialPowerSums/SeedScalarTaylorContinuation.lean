import BinomialPowerSums.SeedScalarProductRankContinuation
import BinomialPowerSums.SeedAlternatingTaylorContinuation

/-!
# Exact characteristic-zero Taylor parts of the actual restored Bessel product spaces

The complete kernel calculation is transported through the proved
coefficient-field multiplication injections. The ordinary Taylor part is exactly
the coefficient-field span of the canonical low companions. For the alternating
family, the complete log-free image is first retained, and its even
part is then descended through the normalized quadratic pullback.

These are characteristic-zero solution-space statements inside the actual restored
images. Identification with the minimal scalar seed operators remains
a separate global propagation obligation.
-/

namespace BinomialPowerSums.SeedScalarTaylorContinuation

open Polynomial Finset TensorChains Companions SeedFactorialContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedScalarCompatibilityContinuation
  SeedLowerImageContinuation SeedChainKernelContinuation SeedScalarProductRankContinuation
  SeedOddPrimitiveArithmeticContinuation
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
set_option backward.isDefEq.respectTransparency false

/-- A coefficient sequence regarded as a log-free formal series. -/
def constantSeries : (ℕ → K) →ₗ[K] LogSeries K where
  toFun a := fun n => C (a n)
  map_add' a b := by funext n; exact C.map_add _ _
  map_smul' c a := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, smul_C, RingHom.id_apply]

omit [CharZero K] in
@[simp] theorem constantSeries_apply (a : ℕ → K) (n : ℕ) :
    constantSeries a n = C (a n) := rfl

omit [CharZero K] in
theorem constantSeries_injective : Function.Injective (constantSeries (K := K)) := by
  intro a b h
  funext n
  have hn := congrArg (fun f : LogSeries K => (f n).coeff 0) h
  simpa only [constantSeries_apply, coeff_C_zero] using hn

omit [CharZero K] in
@[simp] theorem logDerivative_constantSeries (a : ℕ → K) :
    logDerivative (constantSeries a) = 0 := by
  funext n
  exact derivative_C

theorem logDerivative_eq_zero_iff (f : LogSeries K) :
    logDerivative f = 0 ↔ ∃ a : ℕ → K, constantSeries a = f := by
  constructor
  · intro h
    refine ⟨fun n => (f n).coeff 0, ?_⟩
    funext n
    exact (eq_C_of_derivative_eq_zero (congrFun h n)).symm
  · rintro ⟨a, rfl⟩
    exact logDerivative_constantSeries a

/-- The actual factorial-restored multiplication map. -/
def restoredMap (r : ℕ) (ε : K) : Space K r →ₗ[K] LogSeries K :=
  (restoreLinear r).comp (productMap r ε)

theorem restoredMap_logDerivative (r : ℕ) (ε : K) (v : Space K r) :
    logDerivative (restoredMap r ε v) = restoredMap r ε (lower K r v) := by
  change logDerivative (restore r (productMap r ε v)) =
    restore r (productMap r ε (lower K r v))
  rw [← restore_logDerivative, productMap_logDerivative]

theorem restoredMap_bottom (r : ℕ) (ε : K) (j : Fin r) :
    restoredMap r ε (bottom K j) = restore r (primitive r ε j.val) := by
  change restore r (productMap r ε (bottom K j)) = _
  rw [productMap_bottom]

/-- Primitive indices in the ordinary restored lowering image. -/
abbrev OrdinaryBottom (r : ℕ) := BottomIndex (symmetricRemaining r r)

/-- Primitive indices in the alternating restored lowering image. -/
abbrev AlternatingBottom (r : ℕ) := BottomIndex (remainingHeights r r)

/-- The complete ordinary log-free subspace, stated directly in terms
of actual restored primitive products. -/
theorem ordinary_log_free_iff (s : ℕ) (f : LogSeries K) :
    f ∈ restoredProductSpace (s+1) ∧ logDerivative f = 0 ↔
      f ∈ Submodule.span K (Set.range (fun j : OrdinaryBottom (s+1) =>
        restore (s+1) (primitive (s+1) (1 : K) j.val.val))) := by
  let r := s+1
  let T := Submodule.map (lower K r ^ r) (symmetric K r)
  have hi : Function.Injective ((restoredMap r 1).comp T.subtype) := by
    intro v w h
    have he := ordinary_product_injective s
      (a₁ := ⟨v.val, SeedChainKernelContinuation.lower_power_symmetric K r r v.prop⟩)
      (a₂ := ⟨w.val, SeedChainKernelContinuation.lower_power_symmetric K r r w.prop⟩)
      (restore_injective r h)
    exact Subtype.ext (congrArg (fun x : symmetric K r => x.val) he)
  have hh := image_chainSpan_kernel K (symmetricRemaining r r)
    (symmetricRemaining_le r) (restoredMap r 1) logLinear
    (restoredMap_logDerivative r 1)
    (by rw [← symmetric_power_eq_chainSpan]; exact hi) f
  rw [← symmetric_power_eq_chainSpan] at hh
  change f ∈ restoredProductSpace r ∧ logDerivative f = 0 ↔
    f ∈ (bottomSpan K (symmetricRemaining r r)).map (restoredMap r 1) at hh
  simpa only [bottomSpan, Submodule.map_span, ← Set.range_comp,
    Function.comp_def, restoredMap_bottom] using hh

/-- The alternating log-free subspace before the quadratic pullback
contains exactly the surviving primitive products of both parities. -/
theorem alternating_log_free_iff (s : ℕ) (f : LogSeries K) :
    f ∈ restoredAlternatingProductSpace (s+1) ∧ logDerivative f = 0 ↔
      f ∈ Submodule.span K (Set.range (fun j : AlternatingBottom (s+1) =>
        restore (s+1) (primitive (s+1) (-1 : K) j.val.val))) := by
  let r := s+1
  let T := LinearMap.range (lower K r ^ r)
  have hi : Function.Injective ((restoredMap r (-1)).comp T.subtype) := by
    intro v w h
    exact alternating_product_image_injective s (restore_injective r h)
  have hh := image_chainSpan_kernel K (remainingHeights r r)
    (fun _ => Nat.sub_le _ _) (restoredMap r (-1)) logLinear
    (restoredMap_logDerivative r (-1))
    (by rw [← range_power_eq_chain_span]; exact hi) f
  rw [← range_power_eq_chain_span] at hh
  change f ∈ restoredAlternatingProductSpace r ∧ logDerivative f = 0 ↔
    f ∈ (bottomSpan K (remainingHeights r r)).map (restoredMap r (-1)) at hh
  simpa only [bottomSpan, Submodule.map_span, ← Set.range_comp,
    Function.comp_def, restoredMap_bottom] using hh

/-- Exact reindexing of the surviving even primitives by the
canonical companion cutoff. -/
theorem ordinary_primitive_range (r : ℕ) :
    Set.range (fun j : OrdinaryBottom r => restore r (primitive r (1 : K) j.val.val)) =
      Set.range (fun j : Fin ((r+2)/4) => constantSeries (fun n => (ordinaryCompanion r j.val n : K))) := by
  ext f
  constructor
  · rintro ⟨j, rfl⟩
    have hj := j.prop
    have hev : Even j.val.val := by
      unfold symmetricRemaining at hj
      split at hj
      · assumption
      · omega
    have hpar := Nat.even_iff.mp hev
    have hbound : j.val.val/2 < (r+2)/4 := by
      simp only [symmetricRemaining, if_pos hev] at hj
      dsimp [len] at hj
      omega
    refine ⟨⟨j.val.val/2, hbound⟩, ?_⟩
    funext n
    change C (ordinaryCompanion r (j.val.val/2) n : K) =
      restore r (primitive r (1 : K) j.val.val) n
    rw [show j.val.val = 2*(j.val.val/2) by omega, restore_ordinary_primitive]
    simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    let k : Fin r := ⟨2*j.val, by omega⟩
    have hk : 0 < symmetricRemaining r r k := by
      simp only [symmetricRemaining, k, if_pos (even_two_mul j.val)]
      dsimp [len]
      omega
    refine ⟨⟨k, hk⟩, ?_⟩
    funext n
    exact restore_ordinary_primitive r j.val n

omit [CharZero K] in
theorem constantSeries_mem_span_iff {ι : Type*} [Fintype ι]
    (A : ι → ℕ → K) (u : ℕ → K) :
    constantSeries u ∈ Submodule.span K (Set.range (fun j => constantSeries (A j))) ↔
      ∃ c : ι → K, ∀ n, u n = ∑ j, c j * A j n := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n => ?_⟩
    have hn := congrArg (fun f : LogSeries K => (f n).coeff 0) hc
    simpa only [Finset.sum_apply, Pi.smul_apply, constantSeries_apply,
      finsetSum_coeff, coeff_smul, coeff_C_zero, smul_eq_mul] using hn.symm
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, constantSeries_apply,
      smul_C, smul_eq_mul, ← map_sum]
    rw [hc]

/-- Within the actual ordinary restored image, the Taylor series are
exactly the canonical low companions. In positive exponent `r`, the
index bound is `j < (r+2)/4`, equivalently `4*j ≤ r-2` when `r ≥ 2`. -/
theorem ordinary_taylor_iff (s : ℕ) (u : ℕ → K) :
    constantSeries u ∈ restoredProductSpace (s+1) ↔
      ∃ c : Fin ((s+3)/4) → K,
        ∀ n, u n = ∑ j, c j * (ordinaryCompanion (s+1) j.val n : K) := by
  have h := ordinary_log_free_iff s (constantSeries u)
  rw [logDerivative_constantSeries, eq_self, and_true, ordinary_primitive_range,
    constantSeries_mem_span_iff] at h
  exact h


/-- The normalized even coefficient pullback used for the alternating
generating function. -/
def evenPullback : LogSeries K →ₗ[K] LogSeries K where
  toFun f := fun n => (-1 : K)^n • f (2*n)
  map_add' f g := by funext n; exact smul_add _ _ _
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The even `x` subspace, before passing to the quadratic variable. -/
def evenXSpace : Submodule K (LogSeries K) where
  carrier := {f | ∀ n, f (2*n+1) = 0}
  zero_mem' := fun _ => rfl
  add_mem' hf hg n := by simp only [Pi.add_apply, hf n, hg n, add_zero]
  smul_mem' c f hf n := by simp only [Pi.smul_apply, hf n, smul_zero]

theorem evenPullback_even_primitive (r j : ℕ) :
    evenPullback (restore r (primitive r (-1 : K) (2*j))) =
      constantSeries (fun n => (alternatingCompanion r j n : K)) := by
  funext n
  exact restore_alternating_primitive r j n

theorem evenPullback_odd_primitive (r j : ℕ) :
    evenPullback (restore r (primitive r (-1 : K) (2*j+1))) = 0 := by
  funext n
  change (-1 : K)^n • restore r (primitive r (-1 : K) (2*j+1)) (2*n) = 0
  have h := restore_primitive_eq_row (K := K) r (-1) (2*j+1) (2*n)
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [h]
  change (-1 : K)^n • C ((((-1 : ℚ)^(2*j+1) * oddSignedCompanion r j (2*n)) : ℚ) : K) = 0
  rw [SeedAlternatingPrimitiveContinuation.oddSignedCompanion_even_row, mul_zero, Rat.cast_zero, C_0, smul_zero]

theorem even_primitive_mem_evenXSpace (r j : ℕ) :
    restore r (primitive r (-1 : K) (2*j)) ∈ evenXSpace := by
  intro n
  have h := restore_primitive_eq_row (K := K) r (-1) (2*j) (2*n+1)
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [h, SeedAlternatingTaylorContinuation.even_signed_coefficient_odd_row, mul_zero, Rat.cast_zero, C_0]

/-- The actual even, log-free part after normalized quadratic descent. -/
def alternatingTaylorDescent (r : ℕ) : Submodule K (LogSeries K) :=
  (restoredAlternatingProductSpace r ⊓ (logLinear.ker ⊓ evenXSpace)).map evenPullback

theorem mem_alternatingTaylorDescent_iff (r : ℕ) (f : LogSeries K) :
    f ∈ alternatingTaylorDescent r ↔
      ∃ g : LogSeries K, g ∈ restoredAlternatingProductSpace r ∧
        logDerivative g = 0 ∧ (∀ n, g (2*n+1) = 0) ∧ evenPullback g = f := by
  constructor
  · rintro ⟨g, ⟨hg, hd, he⟩, hgf⟩
    exact ⟨g, hg, hd, he, hgf⟩
  · rintro ⟨g, hg, hd, he, hgf⟩
    exact ⟨g, ⟨hg, hd, he⟩, hgf⟩

/-- The even Taylor descent is exactly the canonical alternating
companion span; odd primitive branches are explicitly excluded. -/
theorem alternatingTaylorDescent_eq_span (s : ℕ) :
    alternatingTaylorDescent (s+1) = Submodule.span K
      (Set.range (fun j : Fin ((s+3)/4) => constantSeries (fun n => (alternatingCompanion (s+1) j.val n : K)))) := by
  let r := s+1
  let W := Submodule.span K
    (Set.range (fun j : Fin ((r+2)/4) => constantSeries (fun n => (alternatingCompanion r j.val n : K))))
  have hproj : Submodule.span K (Set.range (fun j : AlternatingBottom r =>
      restore r (primitive r (-1 : K) j.val.val))) ≤ W.comap evenPullback := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change evenPullback (restore r (primitive r (-1 : K) j.val.val)) ∈ W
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
    have hmem : restore r (primitive r (-1 : K) (2*j.val)) ∈
        Submodule.span K (Set.range (fun a : AlternatingBottom r =>
          restore r (primitive r (-1 : K) a.val.val))) :=
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨hspace, hlog⟩ := (alternating_log_free_iff s _).mpr hmem
    refine ⟨restore r (primitive r (-1 : K) (2*j.val)),
      ⟨hspace, hlog, even_primitive_mem_evenXSpace r j.val⟩, ?_⟩
    exact evenPullback_even_primitive r j.val

/-- Exact canonical companion criterion for Taylor series in the
quadratically descended alternating product image. -/
theorem alternating_taylor_iff (s : ℕ) (u : ℕ → K) :
    constantSeries u ∈ alternatingTaylorDescent (s+1) ↔
      ∃ c : Fin ((s+3)/4) → K,
        ∀ n, u n = ∑ j, c j * (alternatingCompanion (s+1) j.val n : K) := by
  rw [alternatingTaylorDescent_eq_span, constantSeries_mem_span_iff]


end
end BinomialPowerSums.SeedScalarTaylorContinuation
