import BinomialPowerSums.SeedJordanTurn

/-!
# A Jordan basis from a family of logarithmic solutions

For each chain take a top vector of logarithmic degree `h j - 1` and
prescribed parity under scaling. Successive differences in the logarithm,
scaled by powers of that eigenvalue, give an actual Jordan basis with
unit superdiagonal. Independence follows by taking the highest logarithmic
derivative in a putative relation.
-/

namespace BinomialPowerSums.SeedJordan

open Module Polynomial Finset TensorChains SeedChainKernelContinuation
  SeedFactorialContinuation SeedBesselTensorContinuation SeedIndicialBound
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}

/-- A Jordan basis for the restriction of an ambient endomorphism to a
subspace. A height zero contributes no basis vectors and no block. -/
def HasBlocks (S : Submodule K V) (T : End K V) (h : Fin r → ℕ) (χ : Fin r → K) : Prop :=
  ∃ B : Basis (Index h) K S, ∀ (j : Fin r) (k : Fin (h j)),
    T (B ⟨j,k⟩).val = χ j • (B ⟨j,k⟩).val +
      if hp : 0 < k.val then (B ⟨j, ⟨k.val - 1, by omega⟩⟩).val else 0

/-- Index of the bottom of a nonempty chain. -/
def base {h : Fin r → ℕ} (i : Index h) : BottomIndex h :=
  ⟨i.1, Nat.zero_lt_of_lt i.2.isLt⟩

private theorem graded_independent {h : Fin r → ℕ} (D : End K V) (v : Index h → V)
    (u : BottomIndex h → V) (hu : LinearIndependent K u)
    (ht : ∀ i, ∃ b : K, b ≠ 0 ∧ (D ^ i.2.val) (v i) = b • u (base i))
    (hz : ∀ i, (D ^ (i.2.val+1)) (v i) = 0) :
    LinearIndependent K v := by
  classical
  let H := Finsupp.linearCombination K u
  have hH : LinearMap.ker H = ⊥ := LinearMap.ker_eq_bot.mpr hu
  let pin (j : BottomIndex h) : V →ₗ[K] K := (Finsupp.lapply j).comp H.leftInverse
  have hp (j k : BottomIndex h) : pin j (u k) = if k = j then 1 else 0 := by
    change H.leftInverse (u k) j = _
    have hs : H (Finsupp.single k 1) = u k := by simp [H]
    rw [← hs, LinearMap.leftInverse_apply_of_inj hH]
    exact Finsupp.single_apply
  rw [Fintype.linearIndependent_iff]
  intro c he i
  by_contra hci
  let A := univ.filter (fun j => c j ≠ 0)
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun j => j.2.val)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hci⟩⟩
  have hcx := (mem_filter.mp hx).2
  have ha := congrArg (fun w => pin (base x) ((D ^ x.2.val) w)) he
  simp only [map_sum, map_smul, map_zero] at ha
  rw [sum_eq_single x] at ha
  · obtain ⟨b, hb, heq⟩ := ht x
    rw [heq, map_smul, hp, if_pos rfl] at ha
    exact mul_ne_zero hcx hb (by simpa only [smul_eq_mul, mul_one] using ha)
  · intro y _ hne
    by_cases hy : c y = 0
    · rw [hy, zero_smul]
    have hle : y.2.val ≤ x.2.val := hmax y (mem_filter.mpr ⟨mem_univ _, hy⟩)
    rcases hle.eq_or_lt with hsame | hlt
    · have hb : base y ≠ base x := by
        intro heq
        apply hne
        obtain ⟨j,k⟩ := x
        obtain ⟨j',k'⟩ := y
        have hj : j' = j := congrArg Subtype.val heq
        subst j'
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hsame))
      obtain ⟨b, _, heq⟩ := ht y
      rw [← hsame, heq, map_smul, hp, if_neg hb, smul_zero, smul_zero]
    · rw [show x.2.val = (x.2.val - (y.2.val + 1)) + (y.2.val + 1) by omega,
        pow_add, End.mul_apply, hz, map_zero, map_zero, smul_zero]
  · simp

variable [CharZero K] {d : ℕ} {h : Fin r → ℕ}

/-- The vector at height `k` is the `h j - 1 - k`th twisted difference
of the top, so that a Jordan step has coefficient exactly one. -/
def blockVector (c : K) (χ : Fin r → K) (v : Fin r → LogSeries K) (i : Index h) :
    LogSeries K :=
  let m := h i.1 - 1 - i.2.val
  χ i.1 ^ m • (diff c ^ m) (v i.1)

private theorem block_leading (c : K) (χ : Fin r → K) (v : Fin r → LogSeries K)
    (hz : ∀ j, 0 < h j → (logLinear ^ h j) (v j) = 0) (i : Index h) :
    (logLinear ^ i.2.val) (blockVector c χ v i) =
      (χ i.1 * c) ^ (h i.1 - 1 - i.2.val) • (logLinear ^ (h i.1 - 1)) (v i.1) := by
  have hi := i.2.isLt
  have ha : i.2.val + (h i.1 - 1 - i.2.val) = h i.1 - 1 := by omega
  simp only [blockVector, map_smul]
  rw [top_diff c _ _ _ (by rw [ha, Nat.sub_add_cancel (by omega), hz _ (by omega)]),
    ha, smul_smul, mul_pow]

private theorem block_independent {c : K} (hc : c ≠ 0) {χ : Fin r → K}
    (hχ : ∀ j, χ j ≠ 0) (v : Fin r → LogSeries K)
    (hz : ∀ j, 0 < h j → (logLinear ^ h j) (v j) = 0)
    (hi : LinearIndependent K (fun j : BottomIndex h =>
      (logLinear ^ (h j.val - 1)) (v j.val))) :
    LinearIndependent K (blockVector (h := h) c χ v) := by
  apply graded_independent logLinear _ _ hi
  · intro i
    exact ⟨_, pow_ne_zero _ (mul_ne_zero (hχ _) hc), block_leading c χ v hz i⟩
  · intro i
    have hi' := i.2.isLt
    rw [pow_succ', End.mul_apply, block_leading c χ v hz, map_smul,
      ← End.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), hz _ (by omega), smul_zero]

private theorem block_step (a c : K) (χ : Fin r → K) (v : Fin r → LogSeries K)
    (hz : ∀ j, 0 < h j → (logLinear ^ h j) (v j) = 0)
    (hs : ∀ j, 0 < h j → scaleX a (v j) = χ j • v j)
    (j : Fin r) (k : Fin (h j)) :
    turn a c (blockVector c χ v (h := h) ⟨j,k⟩) = χ j • blockVector c χ v (h := h) ⟨j,k⟩ +
      if hp : 0 < k.val then blockVector c χ v (h := h) ⟨j, ⟨k.val-1, by omega⟩⟩ else 0 := by
  have hk := k.isLt
  let m := h j - 1 - k.val
  let w := (diff c ^ m) (v j)
  have he : turn a c w = χ j • (diff c w + w) := by
    rw [turn, LinearMap.comp_apply, scaleX_diff c m (hs j (by omega)), map_smul]
    change χ j • translate c w = χ j • (translate c w - w + w)
    rw [sub_add_cancel]
  change turn a c (χ j ^ m • w) = χ j • (χ j ^ m • w) + _
  rw [map_smul, he, smul_add, smul_add, add_comm, smul_comm (χ j ^ m) (χ j) w,
    add_right_inj, smul_smul, ← pow_succ]
  change χ j ^ (m+1) • diff c ((diff c ^ m) (v j)) = _
  rw [← End.mul_apply, ← pow_succ']
  split
  · next hp =>
      rw [show m+1 = h j - 1 - (k.val-1) by unfold m; omega]
      rfl
  · next hp =>
      have hzero : (diff c ^ h j) (v j) = 0 := by
        have ht := top_diff c (h j) 0 (v j) (by
          rw [Nat.zero_add, pow_succ', End.mul_apply, hz _ (by omega), map_zero])
        simpa only [Nat.zero_add, pow_zero, End.one_apply, hz j (by omega), smul_zero] using ht
      rw [show m+1 = h j by unfold m; omega, hzero, smul_zero]

/-- A dimension count and the leading derivatives of prescribed top
vectors certify the full Jordan decomposition of the Euler kernel. -/
theorem blocks_of_tops (Q : Fin (d+1) → K[X]) [FiniteDimensional K (solutionSpace Q)]
    (a : K) {c : K} (hc : c ≠ 0) {χ : Fin r → K} (hχ : ∀ j, χ j ≠ 0)
    (v : Fin r → LogSeries K) (hv : ∀ j, 0 < h j → v j ∈ solutionSpace Q)
    (hz : ∀ j, 0 < h j → (logLinear ^ h j) (v j) = 0)
    (hs : ∀ j, 0 < h j → scaleX a (v j) = χ j • v j)
    (hi : LinearIndependent K (fun j : BottomIndex h =>
      (logLinear ^ (h j.val - 1)) (v j.val)))
    (hd : Fintype.card (Index h) = finrank K (solutionSpace Q)) :
    HasBlocks (solutionSpace Q) (turn a c) h χ := by
  let w : Index h → solutionSpace Q := fun i => ⟨blockVector c χ v i,
    (solutionSpace Q).smul_mem _ (diff_solution Q c _ (hv i.1 (Nat.zero_lt_of_lt i.2.isLt)))⟩
  have hw : LinearIndependent K w :=
    LinearIndependent.of_comp (solutionSpace Q).subtype (block_independent hc hχ v hz hi)
  refine ⟨Basis.mk hw (hw.span_eq_top_of_card_eq_finrank' hd).ge, ?_⟩
  intro j k
  simp only [Basis.mk_apply]
  exact block_step a c χ v hz hs j k

end
end BinomialPowerSums.SeedJordan
