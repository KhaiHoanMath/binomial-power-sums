import BinomialPowerSums.TensorChains
import Mathlib.Tactic.NormNum

/-! # A basis of Jordan chains for the full tensor space

The proof of independence evaluates the highest power of the lowering map
occurring in a purported relation at a suitable entry of the top row.
This works for arbitrary initial pieces of the chains.
-/

namespace BinomialPowerSums.TensorChains

open Finset Module
noncomputable section

variable (K : Type*) [Field K] [CharZero K] {r : ℕ}

/-- A height for each bottom degree, bounded by the available chain length. -/
abbrev Index (s : Fin r → ℕ) := (j : Fin r) × Fin (s j)

/-- Vectors of the selected initial segments, indexed without repetitions. -/
def vectors (s : Fin r → ℕ) (i : Index s) : Space K r :=
  chain K i.1 i.2.val

theorem vectors_linearIndependent (s : Fin r → ℕ) (hs : ∀ j, s j ≤ len j) :
    LinearIndependent K (vectors K s) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let S := univ.filter (fun j ↦ c j ≠ 0)
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun j ↦ j.2.val)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hx' := (mem_filter.mp hx).2
  let z : Fin r := ⟨0, Nat.zero_lt_of_lt x.1.isLt⟩
  have eq := congrArg (fun y ↦ ((lower K r ^ x.2.val) y) z x.1) hc
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
    Pi.zero_apply, vectors] at eq
  rw [sum_eq_single x] at eq
  · obtain ⟨d, hd, hd'⟩ := lower_chain_top K x.1 x.2.val (x.2.isLt.trans_le (hs _))
    rw [hd'] at eq
    exact mul_ne_zero hx' (by simpa [z, bottom] using hd) eq
  · intro y _ hy
    by_cases hy' : c y = 0
    · rw [hy', zero_mul]
    have hle : y.2.val ≤ x.2.val := hmax y (mem_filter.mpr ⟨mem_univ _, hy'⟩)
    have hyl := y.2.isLt.trans_le (hs y.1)
    rcases hle.eq_or_lt with he | he
    · have hne : x.1.val ≠ y.1.val := by
        intro he'
        apply hy
        obtain ⟨j,k⟩ := x
        obtain ⟨j',k'⟩ := y
        have hj : j = j' := Fin.ext he'
        subst j'
        exact Sigma.ext rfl (heq_of_eq (Fin.ext he))
      obtain ⟨d, _, hd⟩ := lower_chain_top K y.1 y.2.val hyl
      rw [← he, hd]
      simp [z, bottom, hne]
    · rw [lower_chain_zero K y.1 y.2.val x.2.val hyl he]
      simp
  · simp

theorem sum_len (r : ℕ) : ∑ j : Fin r, len j = r * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    have hu : ∀ j : Fin r, len j.succ = len j := by
      intro j
      simp only [len, Fin.val_succ]
      omega
    simp_rw [hu]
    rw [ih]
    have hl : len (0 : Fin (r+1)) = 2 * r + 1 := by simp only [len, Fin.val_zero]; omega
    rw [hl]
    ring

theorem vectors_span (r : ℕ) :
    Submodule.span K (Set.range (vectors K (r := r) len)) = ⊤ := by
  apply (vectors_linearIndependent K len (fun _ ↦ le_rfl)).span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_sigma, finrank_pi_fintype]
  simp [sum_len]

/-- Full basis indexed by chains of lengths `2r - 1 - 2j`. -/
def basis (r : ℕ) : Basis (Index (r := r) len) K (Space K r) :=
  Basis.mk (vectors_linearIndependent K len (fun _ ↦ le_rfl)) (vectors_span K r).ge

@[simp] theorem basis_apply (i : Index (r := r) len) :
    basis K r i = chain K i.1 i.2.val := by
  rw [basis, Basis.coe_mk]
  rfl

end
end BinomialPowerSums.TensorChains

/-! # Ranks of powers, on the full tensor space and on symmetric arrays

A linear map acting diagonally by chain preserves or kills each chain
according to whether the scalar is nonzero or zero. On each surviving
chain the image of the `p`-th power loses the last `p` vectors. Applying
this observation to the identity and symmetrization gives both ranks.
-/

namespace BinomialPowerSums.TensorChains

open Finset Module
noncomputable section

variable (K : Type*) [Field K] [CharZero K] {r : ℕ}

/-- Symmetric arrays, as a subspace of the ambient tensor space. -/
def symmetric (r : ℕ) : Submodule K (Space K r) :=
  LinearMap.ker (swap K r - LinearMap.id)

omit [CharZero K] in
theorem mem_symmetric (v : Space K r) :
    v ∈ symmetric K r ↔ ∀ a b, v a b = v b a := by
  rw [symmetric, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h a b
    exact congrFun (congrFun h b) a
  · intro h
    ext a b
    exact h b a

private theorem symmetrization_range (r : ℕ) :
    LinearMap.range (LinearMap.id + swap K r) = symmetric K r := by
  ext v
  rw [mem_symmetric]
  constructor
  · rintro ⟨x, rfl⟩ a b
    exact add_comm _ _
  · intro h
    refine ⟨(2 : K)⁻¹ • v, ?_⟩
    ext a b
    change (2 : K)⁻¹ * v a b + (2 : K)⁻¹ * v b a = v a b
    rw [h b a, ← two_mul, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

private def remaining (w : Fin r → ℕ) (p : ℕ) (j : Fin r) :=
  if w j = 0 then 0 else len j - p

private theorem range_power (F : End K (Space K r)) (w : Fin r → ℕ)
    (hF : ∀ j k, F (chain K j k) = (w j : K) • chain K j k) (p : ℕ) :
    Submodule.map (lower K r ^ p) (LinearMap.range F) =
      Submodule.span K (Set.range (vectors K (remaining w p))) := by
  apply le_antisymm
  · rw [← Submodule.map_top, ← vectors_span K r, Submodule.map_span, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    rw [vectors, hF, map_smul]
    by_cases hw : w i.1 = 0
    · rw [hw, Nat.cast_zero, zero_smul]
      exact Submodule.zero_mem _
    apply Submodule.smul_mem
    rcases lt_or_ge i.2.val p with hp | hp
    · rw [lower_chain_zero K i.1 i.2.val p i.2.isLt hp]
      exact Submodule.zero_mem _
    have hlen : i.2.val - p + p < len i.1 := by
      rw [Nat.sub_add_cancel hp]
      exact i.2.isLt
    obtain ⟨c, _, hc⟩ := lower_chain_power K i.1 (i.2.val - p) p hlen
    rw [Nat.sub_add_cancel hp] at hc
    rw [hc]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨i.1, ⟨i.2.val - p, by rw [remaining, if_neg hw]; omega⟩⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : i.2.val < remaining w p i.1 := i.2.isLt
    unfold remaining at hi
    split at hi
    · omega
    next hw =>
      have hlen : i.2.val + p < len i.1 := by omega
      obtain ⟨c, hc, he⟩ := lower_chain_power K i.1 i.2.val p hlen
      have hw' : (w i.1 : K) ≠ 0 := Nat.cast_ne_zero.mpr hw
      apply ((Submodule.map (lower K r ^ p) (LinearMap.range F)).smul_mem_iff
        (mul_ne_zero hw' hc)).mp
      refine ⟨F (chain K i.1 (i.2.val + p)), LinearMap.mem_range_self _ _, ?_⟩
      rw [hF, map_smul, he, smul_smul, vectors]

private theorem finrank_power (F : End K (Space K r)) (w : Fin r → ℕ)
    (hF : ∀ j k, F (chain K j k) = (w j : K) • chain K j k) (p : ℕ) :
    finrank K (Submodule.map (lower K r ^ p) (LinearMap.range F)) =
      ∑ j, remaining w p j := by
  have hl (j : Fin r) : remaining w p j ≤ len j := by unfold remaining; split <;> omega
  rw [range_power K F w hF p, finrank_span_eq_card (vectors_linearIndependent K _ hl),
    Fintype.card_sigma]
  simp

/-- Rank of any power of the lowering map on the full tensor space. -/
theorem rank_full_power (r p : ℕ) :
    finrank K (LinearMap.range (lower K r ^ p)) = ∑ j : Fin r, (len j - p) := by
  have h := finrank_power K (r := r) LinearMap.id (fun _ ↦ 1) (by intros; simp) p
  rw [LinearMap.range_id, Submodule.map_top] at h
  simpa [remaining] using h

/-- Rank of any power of the lowering map on the symmetric square. -/
theorem rank_symmetric_power (r p : ℕ) :
    finrank K (Submodule.map (lower K r ^ p) (symmetric K r)) =
      ∑ j : Fin r, if Even j.val then len j - p else 0 := by
  let w (j : Fin r) : ℕ := if Even j.val then 2 else 0
  have hF (j : Fin r) (k : ℕ) :
      (LinearMap.id + swap K r : End K (Space K r)) (chain K j k) = (w j : K) • chain K j k := by
    rw [LinearMap.add_apply, LinearMap.id_apply, swap_chain]
    by_cases he : Even j.val
    · rw [he.neg_one_pow, one_smul]
      simp [w, he, two_smul]
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]
      simp [w, he]
  rw [← symmetrization_range, finrank_power K _ w hF]
  apply sum_congr rfl
  intro j _
  by_cases he : Even j.val <;> simp [remaining, w, he]

/-- The rank sum in §9 for the alternating family. -/
theorem rank_full (r : ℕ) :
    finrank K (LinearMap.range (lower K r ^ r)) =
      ∑ j : Fin r, ((2*r-1-2*j.val) - r) :=
  rank_full_power K r r

/-- The rank sum in §9 for the ordinary family. -/
theorem rank_symmetric (r : ℕ) :
    finrank K (Submodule.map (lower K r ^ r) (symmetric K r)) =
      ∑ j : Fin r, if Even j.val then ((2*r-1-2*j.val) - r) else 0 :=
  rank_symmetric_power K r r

end
end BinomialPowerSums.TensorChains
