import BinomialPowerSums.SeedChainKernelContinuation
import BinomialPowerSums.SeedAlternatingProductRankContinuation

/-!
# Exact log-free parts of the actual restored product spaces

The proved multiplication injections carry the finite tensor-chain
kernel calculation to the actual Bessel products. In the ordinary
case the Taylor part is exactly the span of the companions with
`4*j ≤ r-2`. The alternating log-free part retains both parities
before taking the even pullback.

No identification of a scalar seed annihilator with this whole
product space is assumed or asserted here.
-/

namespace BinomialPowerSums.SeedRestoredTaylorContinuation

open Polynomial Finset TensorChains Companions SeedFactorialContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedLowerImageContinuation SeedChainKernelContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A coefficient sequence regarded as a log-free formal series. -/
def constantSeries : (ℕ → ℚ) →ₗ[ℚ] LogSeries ℚ where
  toFun a := fun n => C (a n)
  map_add' a b := by funext n; exact C.map_add _ _
  map_smul' c a := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, smul_C, RingHom.id_apply]

@[simp] theorem constantSeries_apply (a : ℕ → ℚ) (n : ℕ) :
    constantSeries a n = C (a n) := rfl

theorem constantSeries_injective : Function.Injective constantSeries := by
  intro a b h
  funext n
  have hn := congrArg (fun f : LogSeries ℚ => (f n).coeff 0) h
  simpa only [constantSeries_apply, coeff_C_zero] using hn

@[simp] theorem logDerivative_constantSeries (a : ℕ → ℚ) :
    logDerivative (constantSeries a) = 0 := by
  funext n
  exact derivative_C

theorem logDerivative_eq_zero_iff (f : LogSeries ℚ) :
    logDerivative f = 0 ↔ ∃ a : ℕ → ℚ, constantSeries a = f := by
  constructor
  · intro h
    refine ⟨fun n => (f n).coeff 0, ?_⟩
    funext n
    exact (eq_C_of_derivative_eq_zero (congrFun h n)).symm
  · rintro ⟨a, rfl⟩
    exact logDerivative_constantSeries a

/-- The actual factorial-restored multiplication map. -/
def restoredMap (r : ℕ) (ε : ℚ) : Space ℚ r →ₗ[ℚ] LogSeries ℚ :=
  (restoreLinear r).comp (productMap r ε)

theorem restoredMap_logDerivative (r : ℕ) (ε : ℚ) (v : Space ℚ r) :
    logDerivative (restoredMap r ε v) = restoredMap r ε (lower ℚ r v) := by
  change logDerivative (restore r (productMap r ε v)) =
    restore r (productMap r ε (lower ℚ r v))
  rw [← restore_logDerivative, productMap_logDerivative]

theorem restoredMap_bottom (r : ℕ) (ε : ℚ) (j : Fin r) :
    restoredMap r ε (bottom ℚ j) = restore r (primitive r ε j.val) := by
  change restore r (productMap r ε (bottom ℚ j)) = _
  rw [productMap_bottom]

/-- Primitive indices in the ordinary restored lowering image. -/
abbrev OrdinaryBottom (r : ℕ) := BottomIndex (symmetricRemaining r r)

/-- Primitive indices in the alternating restored lowering image. -/
abbrev AlternatingBottom (r : ℕ) := BottomIndex (remainingHeights r r)

/-- The complete ordinary log-free subspace, stated directly in terms
of actual restored primitive products. -/
theorem ordinary_log_free_iff (s : ℕ) (f : LogSeries ℚ) :
    f ∈ restoredProductSpace (s+1) ∧ logDerivative f = 0 ↔
      f ∈ Submodule.span ℚ (Set.range (fun j : OrdinaryBottom (s+1) =>
        restore (s+1) (primitive (s+1) (1 : ℚ) j.val.val))) := by
  let r := s+1
  let T := Submodule.map (lower ℚ r ^ r) (symmetric ℚ r)
  have hi : Function.Injective ((restoredMap r 1).comp T.subtype) := by
    intro v w h
    have he := ordinary_product_injective s
      (a₁ := ⟨v.val, SeedChainKernelContinuation.lower_power_symmetric ℚ r r v.prop⟩)
      (a₂ := ⟨w.val, SeedChainKernelContinuation.lower_power_symmetric ℚ r r w.prop⟩)
      (restore_injective r h)
    exact Subtype.ext (congrArg (fun x : symmetric ℚ r => x.val) he)
  have hh := image_chainSpan_kernel ℚ (symmetricRemaining r r)
    (symmetricRemaining_le r) (restoredMap r 1) logLinear
    (restoredMap_logDerivative r 1)
    (by rw [← symmetric_power_eq_chainSpan]; exact hi) f
  rw [← symmetric_power_eq_chainSpan] at hh
  change f ∈ restoredProductSpace r ∧ logDerivative f = 0 ↔
    f ∈ (bottomSpan ℚ (symmetricRemaining r r)).map (restoredMap r 1) at hh
  simpa only [bottomSpan, Submodule.map_span, ← Set.range_comp,
    Function.comp_def, restoredMap_bottom] using hh

/-- The alternating log-free subspace before the quadratic pullback
contains exactly the surviving primitive products of both parities. -/
theorem alternating_log_free_iff (s : ℕ) (f : LogSeries ℚ) :
    f ∈ restoredAlternatingProductSpace (s+1) ∧ logDerivative f = 0 ↔
      f ∈ Submodule.span ℚ (Set.range (fun j : AlternatingBottom (s+1) =>
        restore (s+1) (primitive (s+1) (-1 : ℚ) j.val.val))) := by
  let r := s+1
  let T := LinearMap.range (lower ℚ r ^ r)
  have hi : Function.Injective ((restoredMap r (-1)).comp T.subtype) := by
    intro v w h
    exact alternating_product_image_injective s (restore_injective r h)
  have hh := image_chainSpan_kernel ℚ (remainingHeights r r)
    (fun _ => Nat.sub_le _ _) (restoredMap r (-1)) logLinear
    (restoredMap_logDerivative r (-1))
    (by rw [← range_power_eq_chain_span]; exact hi) f
  rw [← range_power_eq_chain_span] at hh
  change f ∈ restoredAlternatingProductSpace r ∧ logDerivative f = 0 ↔
    f ∈ (bottomSpan ℚ (remainingHeights r r)).map (restoredMap r (-1)) at hh
  simpa only [bottomSpan, Submodule.map_span, ← Set.range_comp,
    Function.comp_def, restoredMap_bottom] using hh

/-- Exact reindexing of the surviving even primitives by the
canonical companion cutoff. -/
theorem ordinary_primitive_range (r : ℕ) :
    Set.range (fun j : OrdinaryBottom r => restore r (primitive r (1 : ℚ) j.val.val)) =
      Set.range (fun j : Fin ((r+2)/4) => constantSeries (ordinaryCompanion r j.val)) := by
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
    change C (ordinaryCompanion r (j.val.val/2) n) =
      restore r (primitive r (1 : ℚ) j.val.val) n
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

theorem constantSeries_mem_span_iff {ι : Type*} [Fintype ι]
    (A : ι → ℕ → ℚ) (u : ℕ → ℚ) :
    constantSeries u ∈ Submodule.span ℚ (Set.range (fun j => constantSeries (A j))) ↔
      ∃ c : ι → ℚ, ∀ n, u n = ∑ j, c j * A j n := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n => ?_⟩
    have hn := congrArg (fun f : LogSeries ℚ => (f n).coeff 0) hc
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
theorem ordinary_taylor_iff (s : ℕ) (u : ℕ → ℚ) :
    constantSeries u ∈ restoredProductSpace (s+1) ↔
      ∃ c : Fin ((s+3)/4) → ℚ,
        ∀ n, u n = ∑ j, c j * ordinaryCompanion (s+1) j.val n := by
  have h := ordinary_log_free_iff s (constantSeries u)
  rw [logDerivative_constantSeries, eq_self, and_true, ordinary_primitive_range,
    constantSeries_mem_span_iff] at h
  exact h

end
end BinomialPowerSums.SeedRestoredTaylorContinuation
