import BinomialPowerSums.SeedLowerImageContinuation
import BinomialPowerSums.SeedSymmetricImageContinuation

/-!
# Exact primitive kernels of the retained tensor chains

On any collection of initial Jordan-chain segments, the lowering
kernel consists exactly of the retained bottom vectors. The symmetric
lowering image is also identified with its retained even chains.
-/

namespace BinomialPowerSums.SeedChainKernelContinuation

open Module Finset TensorChains
noncomputable section

variable (K : Type*) [Field K] [CharZero K] {r : ℕ}

/-- A bottom vector is present precisely when its chain height is positive. -/
abbrev BottomIndex {r : ℕ} (h : Fin r → ℕ) := {j : Fin r // 0 < h j}

/-- The span of the retained primitive vectors. -/
def bottomSpan (h : Fin r → ℕ) : Submodule K (Space K r) :=
  Submodule.span K (Set.range (fun j : BottomIndex h => bottom K j.val))

omit [CharZero K] in
theorem bottomSpan_le_chainSpan (h : Fin r → ℕ) :
    bottomSpan K h ≤ Submodule.span K (Set.range (vectors K h)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submodule.subset_span
  exact ⟨⟨j.val, ⟨0, j.prop⟩⟩, chain_zero K j.val⟩

omit [CharZero K] in
theorem bottomSpan_le_kernel (h : Fin r → ℕ) :
    bottomSpan K h ≤ (lower K r).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact lower_bottom K j.val

/-- No positive-height chain coefficient can remain in the lowering
kernel. -/
theorem mem_bottomSpan_of_lower_zero (h : Fin r → ℕ) (hh : ∀ j, h j ≤ len j)
    {v : Space K r} (hv : v ∈ Submodule.span K (Set.range (vectors K h)))
    (hz : lower K r v = 0) : v ∈ bottomSpan K h := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
  have hcoeff (i : Index h) (hi : 0 < i.2.val) : c i = 0 := by
    by_contra hci
    let S := univ.filter (fun j => c j ≠ 0)
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun j => j.2.val)
      ⟨i, mem_filter.mpr ⟨mem_univ _, hci⟩⟩
    have hx' := (mem_filter.mp hx).2
    have hxp : 0 < x.2.val := hi.trans_le
      (hmax i (mem_filter.mpr ⟨mem_univ _, hci⟩))
    have hpower : (lower K r ^ x.2.val) v = 0 := by
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hxp)
      rw [ha, pow_succ, End.mul_apply, hz, map_zero]
    let z : Fin r := ⟨0, Nat.zero_lt_of_lt x.1.isLt⟩
    have he := congrArg (fun y => ((lower K r ^ x.2.val) y) z x.1) hc
    rw [hpower] at he
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, vectors] at he
    rw [sum_eq_single x] at he
    · obtain ⟨d, hd, hd'⟩ := lower_chain_top K x.1 x.2.val
        (x.2.isLt.trans_le (hh _))
      rw [hd'] at he
      exact mul_ne_zero hx' (by simpa [z, bottom] using hd) he
    · intro y _ hy
      by_cases hy' : c y = 0
      · rw [hy', zero_mul]
      have hle : y.2.val ≤ x.2.val := hmax y (mem_filter.mpr ⟨mem_univ _, hy'⟩)
      have hyl := y.2.isLt.trans_le (hh y.1)
      rcases hle.eq_or_lt with heq | hlt
      · have hne : x.1.val ≠ y.1.val := by
          intro hsame
          apply hy
          obtain ⟨j,k⟩ := x
          obtain ⟨j',k'⟩ := y
          have hj : j = j' := Fin.ext hsame
          subst j'
          exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
        obtain ⟨d, _, hd⟩ := lower_chain_top K y.1 y.2.val hyl
        rw [← heq, hd]
        simp [z, bottom, hne]
      · rw [lower_chain_zero K y.1 y.2.val x.2.val hyl hlt]
        simp
    · simp
  rw [← hc]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.2.val = 0
  · rw [vectors, hi, chain_zero]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨i.1, Nat.zero_lt_of_lt i.2.isLt⟩, rfl⟩
  · rw [hcoeff i (Nat.pos_of_ne_zero hi), zero_smul]
    exact Submodule.zero_mem _

/-- Exact kernel classification for arbitrary retained initial chain segments. -/
theorem chainSpan_lower_kernel (h : Fin r → ℕ) (hh : ∀ j, h j ≤ len j)
    (v : Space K r) :
    v ∈ Submodule.span K (Set.range (vectors K h)) ∧ lower K r v = 0 ↔
      v ∈ bottomSpan K h := by
  constructor
  · rintro ⟨hv, hz⟩
    exact mem_bottomSpan_of_lower_zero K h hh hv hz
  · intro hv
    exact ⟨bottomSpan_le_chainSpan K h hv, bottomSpan_le_kernel K h hv⟩

omit [CharZero K] in
/-- Every initial chain span is invariant under lowering. -/
theorem chainSpan_lower_invariant (h : Fin r → ℕ) :
    Submodule.span K (Set.range (vectors K h)) ≤
      (Submodule.span K (Set.range (vectors K h))).comap (lower K r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change lower K r (chain K i.1 i.2.val) ∈
    Submodule.span K (Set.range (vectors K h))
  rcases i with ⟨j, k, hk⟩
  cases k with
  | zero => rw [chain_zero, lower_bottom]; exact Submodule.zero_mem _
  | succ k =>
    rw [lower_chain_succ]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨j, ⟨k, by omega⟩⟩, rfl⟩

/-- An injective intertwining realization carries the exact chain
kernel to the exact zero-derivative subspace of its image. -/
theorem image_chainSpan_kernel {V : Type*} [AddCommGroup V] [Module K V]
    (h : Fin r → ℕ) (hh : ∀ j, h j ≤ len j)
    (F : Space K r →ₗ[K] V) (D : Module.End K V)
    (hF : ∀ v, D (F v) = F (lower K r v))
    (hi : Function.Injective
      (F.comp (Submodule.span K (Set.range (vectors K h))).subtype))
    (f : V) :
    f ∈ (Submodule.span K (Set.range (vectors K h))).map F ∧ D f = 0 ↔
      f ∈ (bottomSpan K h).map F := by
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hz⟩
    have hl : lower K r v = 0 := by
      have he : F (lower K r v) = F 0 := by rw [← hF, hz, map_zero]
      have he' := hi (a₁ := ⟨lower K r v, chainSpan_lower_invariant K h hv⟩)
        (a₂ := ⟨0, Submodule.zero_mem _⟩) he
      exact congrArg Subtype.val he'
    exact ⟨v, mem_bottomSpan_of_lower_zero K h hh hv hl, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, bottomSpan_le_chainSpan K h hv, rfl⟩, ?_⟩
    rw [hF, show lower K r v = 0 from bottomSpan_le_kernel K h hv, map_zero]

/-- Heights of the even chains surviving a lowering power. -/
def symmetricRemaining (r p : ℕ) (j : Fin r) : ℕ :=
  if Even j.val then len j - p else 0

theorem symmetricRemaining_le (p : ℕ) (j : Fin r) :
    symmetricRemaining r p j ≤ len j := by
  unfold symmetricRemaining
  split <;> omega

/-- The actual symmetric lowering image is the span of its retained
initial even chain segments. -/
theorem symmetric_power_eq_chainSpan (r p : ℕ) :
    Submodule.map (lower K r ^ p) (symmetric K r) =
      Submodule.span K (Set.range (vectors K (symmetricRemaining r p))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := i.2.isLt
    have hev : Even i.1.val := by
      unfold symmetricRemaining at hi
      split at hi
      · assumption
      · omega
    have hlen : i.2.val + p < len i.1 := by
      simp only [symmetricRemaining, if_pos hev] at hi
      omega
    obtain ⟨c, hc, he⟩ := lower_chain_power K i.1 i.2.val p hlen
    apply ((Submodule.map (lower K r ^ p) (symmetric K r)).smul_mem_iff hc).mp
    refine ⟨chain K i.1 (i.2.val+p), ?_, he⟩
    change swap K r (chain K i.1 (i.2.val+p)) - chain K i.1 (i.2.val+p) = 0
    rw [swap_chain, hev.neg_one_pow, one_smul, sub_self]
  · rw [finrank_span_eq_card
      (vectors_linearIndependent K _ (symmetricRemaining_le (r := r) p)),
      Fintype.card_sigma, rank_symmetric_power]
    apply Finset.sum_congr rfl
    intro j _
    exact Fintype.card_fin (symmetricRemaining r p j)

omit [CharZero K] in
theorem lower_power_symmetric (r p : ℕ) :
    Submodule.map (lower K r ^ p) (symmetric K r) ≤ symmetric K r := by
  have hc (v : Space K r) : swap K r (lower K r v) = lower K r (swap K r v) := by
    ext a b
    exact add_comm _ _
  have hp (v : Space K r) :
      swap K r ((lower K r ^ p) v) = (lower K r ^ p) (swap K r v) := by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ', Module.End.mul_apply, hc, ih, Module.End.mul_apply]
  rintro _ ⟨v, hv, rfl⟩
  change swap K r ((lower K r ^ p) v) - (lower K r ^ p) v = 0
  have hv' : swap K r v = v := sub_eq_zero.mp hv
  rw [hp, hv', sub_self]

end
end BinomialPowerSums.SeedChainKernelContinuation
