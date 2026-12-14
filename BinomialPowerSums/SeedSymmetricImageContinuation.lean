import BinomialPowerSums.TensorChainsRank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Detecting a symmetric tensor kernel on its primitive chains

For an intertwining map from the tensor lowering operator, independence
of the images of the even primitive vectors implies injectivity on the
entire symmetric tensor space. The proof uses the already certified
Jordan chains and isolates a maximal height in a purported relation.
It requires no algebraic-group classification.
-/

namespace BinomialPowerSums.SeedSymmetricImageContinuation

open Module Finset TensorChains
noncomputable section

variable (K : Type*) [Field K] [CharZero K] {r : ℕ}

/-- The primitive indices belonging to the symmetric square. -/
abbrev EvenIndex (r : ℕ) := {j : Fin r // Even j.val}

/-- Retain exactly the even Jordan chains. -/
def symmetricHeights (r : ℕ) (j : Fin r) : ℕ :=
  if Even j.val then len j else 0

private theorem height_le (j : Fin r) : symmetricHeights r j ≤ len j := by
  unfold symmetricHeights
  split <;> omega

private theorem index_even (i : Index (symmetricHeights r)) : Even i.1.val := by
  have hi := i.2.isLt
  unfold symmetricHeights at hi
  split at hi
  · assumption
  · omega

/-- The even chains span precisely the existing symmetric-array submodule. -/
theorem symmetric_eq_chain_span (r : ℕ) :
    symmetric K r = Submodule.span K (Set.range (vectors K (symmetricHeights r))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change swap K r (vectors K (symmetricHeights r) i) -
      vectors K (symmetricHeights r) i = 0
    rw [vectors, swap_chain, (index_even i).neg_one_pow, one_smul, sub_self]
  · rw [finrank_span_eq_card (vectors_linearIndependent K _ (height_le (r := r))),
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h := rank_symmetric_power K r 0
    have hz : lower K r ^ 0 = (LinearMap.id : End K (Space K r)) := rfl
    rw [hz, Submodule.map_id] at h
    simpa only [Nat.sub_zero, symmetricHeights] using h.symm

variable {K} {V : Type*} [AddCommGroup V] [Module K V]

/-- Independence of primitive images propagates along all the even
Jordan chains under an intertwining map. -/
theorem even_chain_images_linearIndependent
    (F : Space K r →ₗ[K] V) (D : End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hb : LinearIndependent K (fun j : EvenIndex r => F (bottom K j.val))) :
    LinearIndependent K (fun i : Index (symmetricHeights r) =>
      F (vectors K (symmetricHeights r) i)) := by
  classical
  let H := Finsupp.linearCombination K (fun j : EvenIndex r => F (bottom K j.val))
  have hH : LinearMap.ker H = ⊥ := LinearMap.ker_eq_bot.mpr hb
  let coordinate (j : EvenIndex r) : V →ₗ[K] K :=
    (Finsupp.lapply j).comp H.leftInverse
  have hc (j k : EvenIndex r) :
      coordinate j (F (bottom K k.val)) = if k = j then 1 else 0 := by
    change H.leftInverse (F (bottom K k.val)) j = _
    have hs : H (Finsupp.single k 1) = F (bottom K k.val) := by simp [H]
    rw [← hs, LinearMap.leftInverse_apply_of_inj hH]
    exact Finsupp.single_apply
  have hpow (p : ℕ) (v : Space K r) : (D ^ p) (F v) = F ((lower K r ^ p) v) := by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ', End.mul_apply, ih, hF, pow_succ', End.mul_apply]
  rw [Fintype.linearIndependent_iff]
  intro c hz i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun j => j.2.val)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hx' := (mem_filter.mp hx).2
  let xj : EvenIndex r := ⟨x.1, index_even x⟩
  have he := congrArg (fun y => coordinate xj ((D ^ x.2.val) y)) hz
  simp only [map_sum, map_smul, map_zero] at he
  simp_rw [hpow] at he
  rw [sum_eq_single x] at he
  · obtain ⟨d, hd, hd'⟩ := lower_chain_top K x.1 x.2.val
      (x.2.isLt.trans_le (height_le _))
    rw [vectors, hd', map_smul, map_smul, hc xj xj, if_pos rfl] at he
    exact mul_ne_zero hx' hd (by simpa only [smul_eq_mul, mul_one] using he)
  · intro y _ hy
    by_cases hy' : c y = 0
    · rw [hy', zero_smul]
    have hle : y.2.val ≤ x.2.val := hmax y (mem_filter.mpr ⟨mem_univ _, hy'⟩)
    have hyl := y.2.isLt.trans_le (height_le y.1)
    rcases hle.eq_or_lt with heq | hlt
    · let yj : EvenIndex r := ⟨y.1, index_even y⟩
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

/-- Checking the even primitive images excludes the whole symmetric-array kernel. -/
theorem symmetric_disjoint_kernel
    (F : Space K r →ₗ[K] V) (D : End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hb : LinearIndependent K (fun j : EvenIndex r => F (bottom K j.val))) :
    Disjoint (symmetric K r) F.ker := by
  rw [symmetric_eq_chain_span]
  exact Submodule.range_ker_disjoint (even_chain_images_linearIndependent F D hF hb)

/-- Injectivity on the actual symmetric submodule, for dimension transfer. -/
theorem symmetric_restriction_injective
    (F : Space K r →ₗ[K] V) (D : End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hb : LinearIndependent K (fun j : EvenIndex r => F (bottom K j.val))) :
    Function.Injective (F.comp (symmetric K r).subtype) := by
  intro v w he
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hs : v.val - w.val ∈ symmetric K r := (symmetric K r).sub_mem v.prop w.prop
  have hk : v.val - w.val ∈ F.ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact he
  exact (disjoint_iff_inf_le.mp (symmetric_disjoint_kernel F D hF hb)) ⟨hs, hk⟩

end
end BinomialPowerSums.SeedSymmetricImageContinuation
