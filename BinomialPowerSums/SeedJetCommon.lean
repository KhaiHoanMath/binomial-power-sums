import BinomialPowerSums.SeedSharpReverse
import BinomialPowerSums.SeedPropagationFactors
import BinomialPowerSums.SeedScalarTaylorContinuation

/-!
# From polynomial jet propagation to irreducibility for Euler operators

The argument applies in characteristic zero over any field for which the
two-factor jet propagation property is proved. Both signs are handled on
the Bessel variable, before quadratic descent.
-/

namespace BinomialPowerSums.SeedJetCommon

open Polynomial TensorChains SeedFactorialContinuation SeedBesselProductContinuation
  SeedBesselTensorContinuation SeedScalarProductRankContinuation SeedScalarTaylorContinuation
  SeedIndicialBound SeedPropagation SeedJetEvaluation
  SeedLowerImageContinuation SeedChainKernelContinuation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {ε : K}

def Transfers (s : ℕ) (ε : K) : Prop :=
  ∀ {d : ℕ} {H G : Pair.Index s → LogSeries K},
    Horizontal (Pair.raise s ε) (Pair.wrap s ε) H → H (0,0) ≠ 0 →
    ∀ Q : Fin (d+1) → K[X], applyOperator Q (H (0,0)) = 0 →
      Horizontal (Pair.raise s ε) (Pair.wrap s ε) G → applyOperator Q (G (0,0)) = 0

def image (ε : K) (v : Space K (s+1)) :=
  restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v))

theorem transfer (ht : Transfers s ε) {d : ℕ} (Q : Fin (d+1) → K[X])
    (v w : Space K (s+1)) (hne : image ε v ≠ 0)
    (hp : applyOperator Q (image ε v) = 0) : applyOperator Q (image ε w) = 0 := by
  obtain ⟨H,hH,he⟩ := SeedSharp.vector_of_product ε ((lower K (s+1) ^ (s+1)) v)
  obtain ⟨G,hG,hg⟩ := SeedSharp.vector_of_product ε w
  rw [← productMap_iterate] at he
  have hn : H (0,0) ≠ 0 := by
    intro hz
    apply hne
    rw [image,← he,hz]
    funext n
    simp [restore]
  have hflat : applyOperator (flatten (s+1) Q) (H (0,0)) = 0 := by
    apply restore_injective (s+1)
    rw [he,restore_intertwining,show applyOperator Q (restore (s+1)
      (logDerivative^[s+1] (productMap (s+1) ε v))) = 0 from hp]
    funext n
    simp [restore,eulerAction]
  have hf := ht hH hn _ hflat hG
  rw [hg] at hf
  exact restored_derivatives_solution _ _ _ hf

theorem common (ht : Transfers s ε) (W : Submodule K (LogSeries K))
    (hw : ∀ f ∈ W, ∃ v : Space K (s+1), image ε v = f)
    (f : LogSeries K) (hf : f ∈ W) (hne : f ≠ 0) :
    CommonEquations f W := by
  obtain ⟨v,rfl⟩ := hw f hf
  constructor
  · intro d Q h w hw'
    obtain ⟨u,rfl⟩ := hw w hw'
    exact transfer ht Q v u hne h
  · intro d Q w hw' hn h
    obtain ⟨u,rfl⟩ := hw w hw'
    exact transfer ht Q u v hn h

def seed (r : ℕ) (ε : K) := restore r (primitive r ε 0)

theorem seed_ne_zero (r : ℕ) (ε : K) : seed r ε ≠ 0 := by
  intro hz
  have h := congrFun hz 0
  simp [seed,SeedBesselContinuation.restore_zero,primitive,convolution,
    basisSeries_zero_coefficient] at h

theorem ordinary_common (hs : 0 < s) (ht : Transfers s (1 : K)) :
    CommonEquations (seed (s+1) (1 : K)) (restoredProductSpace (s+1)) := by
  refine common ht _ ?_ _ ?_ (seed_ne_zero _ _)
  · intro f hf
    obtain ⟨v,_,hv⟩ := (mem_restoredProductSpace_iff _ _).mp hf
    exact ⟨v,hv⟩
  · have hk : 0 < symmetricRemaining (s+1) (s+1) (0 : Fin (s+1)) := by
      simp [symmetricRemaining,len]
      omega
    exact ((ordinary_log_free_iff s _).mpr
      (Submodule.subset_span ⟨⟨0,hk⟩,rfl⟩)).1

theorem alternating_common (hs : 0 < s) (ht : Transfers s (-1 : K)) :
    CommonEquations (seed (s+1) (-1 : K)) (restoredAlternatingProductSpace (s+1)) := by
  refine common ht _ ?_ _ ?_ (seed_ne_zero _ _)
  · intro f hf
    exact (mem_restoredAlternatingProductSpace_iff _ _).mp hf
  · have hk : 0 < remainingHeights (s+1) (s+1) (0 : Fin (s+1)) := by
      dsimp [remainingHeights,len]
      omega
    exact ((alternating_log_free_iff s _).mpr
      (Submodule.subset_span ⟨⟨0,hk⟩,rfl⟩)).1

/-- No composition of two nonzero lower-order polynomial Euler operators
annihilates the series. No restriction is placed on the shift degrees. -/
def NoFactorization (f : LogSeries K) (r : ℕ) : Prop :=
  ∀ {e d : ℕ} (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]),
    Q ≠ 0 → P ≠ 0 → (∀ j, (Q j).natDegree < r) → (∀ i, (P i).natDegree < r) →
    applyOperator Q (applyOperator P f) ≠ 0

theorem noFactorization {W : Submodule K (LogSeries K)} {f : LogSeries K}
    (hf : CommonEquations f W) :
    NoFactorization f (Module.finrank K W) := by
  intro e d Q P hn hp hqord hpord he
  let r := Module.finrank K W
  have hr : r - 1 < r := by have := hqord 0; dsimp [r]; omega
  have hP := hf.factor hr Q hn (fun j => Nat.le_sub_one_of_lt (hqord j)) P he
  obtain ⟨hfd,hb⟩ := dimension_bound hp (m := r - 1)
    (fun i => Nat.le_sub_one_of_lt (hpord i))
  exact hr.not_ge ((Submodule.finrank_mono (hf.forward P hP)).trans hb)

theorem ordinary_noFactorization (hs : 0 < s) (ht : Transfers s (1 : K)) :
    NoFactorization (seed (s+1) (1 : K)) ((s+2)^2/8) := by
  rw [← restoredProductSpace_finrank (K := K) s]
  exact noFactorization (ordinary_common hs ht)

theorem alternating_noFactorization (hs : 0 < s) (ht : Transfers s (-1 : K)) :
    NoFactorization (seed (s+1) (-1 : K)) ((s+1)^2/4) := by
  rw [← restoredAlternatingProductSpace_finrank (K := K) s]
  exact noFactorization (alternating_common hs ht)

end
end BinomialPowerSums.SeedJetCommon
