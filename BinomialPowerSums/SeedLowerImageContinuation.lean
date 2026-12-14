import BinomialPowerSums.TensorChainsRank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Detecting the kernel on an image of tensor lowering

Only the primitive chains surviving a given power matter on its image.
Independence of their images under an intertwining map implies
injectivity on that entire image. This formulation does not require
the primitive vectors of killed chains to have nonzero images.
-/

namespace BinomialPowerSums.SeedLowerImageContinuation

open Module Finset TensorChains
noncomputable section

variable (K : Type*) [Field K] [CharZero K] {r : ℕ}

/-- Primitive indices of chains surviving the indicated power. -/
abbrev SurvivingIndex (r p : ℕ) := {j : Fin r // p < len j}

/-- Initial pieces of the chains remaining after lowering. -/
def remainingHeights (r p : ℕ) (j : Fin r) : ℕ := len j - p

private theorem height_le (p : ℕ) (j : Fin r) : remainingHeights r p j ≤ len j :=
  Nat.sub_le _ _

private theorem index_survives {p : ℕ} (i : Index (remainingHeights r p)) :
    p < len i.1 := by
  have hi := i.2.isLt
  dsimp [remainingHeights] at hi
  omega

/-- The retained initial chain segments span exactly the image of the
power of the lowering map. -/
theorem range_power_eq_chain_span (r p : ℕ) :
    LinearMap.range (lower K r ^ p) =
      Submodule.span K (Set.range (vectors K (remainingHeights r p))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := i.2.isLt
    have hlen : i.2.val + p < len i.1 := by
      dsimp [remainingHeights] at hi
      omega
    obtain ⟨c, hc, he⟩ := lower_chain_power K i.1 i.2.val p hlen
    apply ((LinearMap.range (lower K r ^ p)).smul_mem_iff hc).mp
    exact ⟨chain K i.1 (i.2.val+p), he⟩
  · rw [finrank_span_eq_card
      (vectors_linearIndependent K _ (height_le (r := r) p)),
      Fintype.card_sigma, rank_full_power]
    apply Finset.sum_congr rfl
    intro j _
    exact Fintype.card_fin (remainingHeights r p j)

variable {K} {V : Type*} [AddCommGroup V] [Module K V]

/-- Independence propagates from the surviving primitive images along
all their retained Jordan-chain segments. -/
theorem remaining_chain_images_linearIndependent (p : ℕ)
    (F : Space K r →ₗ[K] V) (D : End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hb : LinearIndependent K (fun j : SurvivingIndex r p => F (bottom K j.val))) :
    LinearIndependent K (fun i : Index (remainingHeights r p) =>
      F (vectors K (remainingHeights r p) i)) := by
  classical
  let H := Finsupp.linearCombination K
    (fun j : SurvivingIndex r p => F (bottom K j.val))
  have hH : LinearMap.ker H = ⊥ := LinearMap.ker_eq_bot.mpr hb
  let coordinate (j : SurvivingIndex r p) : V →ₗ[K] K :=
    (Finsupp.lapply j).comp H.leftInverse
  have hc (j k : SurvivingIndex r p) :
      coordinate j (F (bottom K k.val)) = if k = j then 1 else 0 := by
    change H.leftInverse (F (bottom K k.val)) j = _
    have hs : H (Finsupp.single k 1) = F (bottom K k.val) := by simp [H]
    rw [← hs, LinearMap.leftInverse_apply_of_inj hH]
    exact Finsupp.single_apply
  have hpow (q : ℕ) (v : Space K r) : (D ^ q) (F v) = F ((lower K r ^ q) v) := by
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ', End.mul_apply, ih, hF, pow_succ', End.mul_apply]
  rw [Fintype.linearIndependent_iff]
  intro c hz i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun j => j.2.val)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hx' := (mem_filter.mp hx).2
  let xj : SurvivingIndex r p := ⟨x.1, index_survives x⟩
  have he := congrArg (fun y => coordinate xj ((D ^ x.2.val) y)) hz
  simp only [map_sum, map_smul, map_zero] at he
  simp_rw [hpow] at he
  rw [sum_eq_single x] at he
  · obtain ⟨d, hd, hd'⟩ := lower_chain_top K x.1 x.2.val
      (x.2.isLt.trans_le (height_le p _))
    rw [vectors, hd', map_smul, map_smul, hc xj xj, if_pos rfl] at he
    exact mul_ne_zero hx' hd (by simpa only [smul_eq_mul, mul_one] using he)
  · intro y _ hy
    by_cases hy' : c y = 0
    · rw [hy', zero_smul]
    have hle : y.2.val ≤ x.2.val := hmax y (mem_filter.mpr ⟨mem_univ _, hy'⟩)
    have hyl := y.2.isLt.trans_le (height_le p y.1)
    rcases hle.eq_or_lt with heq | hlt
    · let yj : SurvivingIndex r p := ⟨y.1, index_survives y⟩
      have hne : yj ≠ xj := by
        intro hj
        apply hy
        obtain ⟨j,k⟩ := x
        obtain ⟨j',k'⟩ := y
        have hj' : j' = j := congrArg Subtype.val hj
        subst j'
        exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
      obtain ⟨d, _, hd⟩ := lower_chain_top K y.1 y.2.val hyl
      rw [vectors, ← heq, hd, map_smul, map_smul]
      change c y • (d • coordinate xj (F (bottom K yj.val))) = 0
      rw [hc xj yj, if_neg hne, smul_zero, smul_zero]
    · rw [vectors, lower_chain_zero K y.1 y.2.val x.2.val hyl hlt,
        map_zero, map_zero, smul_zero]
  · simp

/-- Independence of the surviving primitive images excludes the
kernel on the image of lowering. -/
theorem range_power_disjoint_kernel (p : ℕ)
    (F : Space K r →ₗ[K] V) (D : End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hb : LinearIndependent K (fun j : SurvivingIndex r p => F (bottom K j.val))) :
    Disjoint (LinearMap.range (lower K r ^ p)) F.ker := by
  rw [range_power_eq_chain_span]
  exact Submodule.range_ker_disjoint (remaining_chain_images_linearIndependent p F D hF hb)

/-- The actual restriction is injective even when killed chains have
zero image under the intertwining map. -/
theorem range_power_restriction_injective (p : ℕ)
    (F : Space K r →ₗ[K] V) (D : End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hb : LinearIndependent K (fun j : SurvivingIndex r p => F (bottom K j.val))) :
    Function.Injective (F.comp (LinearMap.range (lower K r ^ p)).subtype) := by
  intro v w he
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hs : v.val - w.val ∈ LinearMap.range (lower K r ^ p) :=
    (LinearMap.range (lower K r ^ p)).sub_mem v.prop w.prop
  have hk : v.val - w.val ∈ F.ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact he
  exact (disjoint_iff_inf_le.mp (range_power_disjoint_kernel p F D hF hb)) ⟨hs, hk⟩

end
end BinomialPowerSums.SeedLowerImageContinuation
