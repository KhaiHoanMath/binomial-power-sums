import BinomialPowerSums.SeedJordanBasis
import BinomialPowerSums.SeedJordanParity

/-!
# Exact formal monodromy of both minimal seed equations at zero

The basis is on the full kernel in ℂ[L][[x]]. In the ordinary case
`x = z`. For the alternating equation we use `z = -x²`, so one positive
turn downstairs scales `x` by `-1` and translates `L` by `πi`. The
statements use the algebraic substitutions directly.
-/

namespace BinomialPowerSums.SeedJordan

open Module Polynomial TensorChains SeedChainKernelContinuation SeedLowerImageContinuation
  SeedSymmetricImageContinuation SeedFactorialContinuation SeedBesselTensorContinuation
  SeedScalarPrimitiveContinuation SeedScalarProductRankContinuation SeedScalarTaylorContinuation
  SeedIndicialBound SeedJetCommon
noncomputable section

variable {r d : ℕ}

/-- The ordinary rows have precisely the even bottom indices. -/
def ordinaryHeight (j : Fin r) := if Even j.val then r - 1 - 2 * j.val else 0

/-- Before alternating descent, all bottom indices occur. -/
def alternatingHeight (j : Fin r) := r - 1 - 2 * j.val

theorem ordinaryHeight_eq (r : ℕ) : @ordinaryHeight r = symmetricRemaining r r := by
  funext j
  unfold ordinaryHeight symmetricRemaining len
  split <;> omega

theorem alternatingHeight_eq (r : ℕ) : @alternatingHeight r = remainingHeights r r := by
  funext j
  unfold alternatingHeight remainingHeights len
  omega

private theorem restored_blocks {h : Fin r → ℕ} (hh : ∀ j, h j ≤ len j)
    (Q : Fin (d+1) → ℂ[X]) [FiniteDimensional ℂ (solutionSpace Q)]
    (ε a : ℂ) {c : ℂ} (hc : c ≠ 0) {χ : Fin r → ℂ} (hχ : ∀ j, χ j ≠ 0)
    (hv : solutionSpace Q =
      (Submodule.span ℂ (Set.range (vectors ℂ h))).map (restoredMap r ε))
    (hs : ∀ j k, scaleX a (restoredMap r ε (chain ℂ j k)) =
      χ j • restoredMap r ε (chain ℂ j k))
    (hi : LinearIndependent ℂ (fun j : BottomIndex h => productMap r ε (bottom ℂ j.val)))
    (hd : (∑ j, h j) = finrank ℂ (solutionSpace Q)) :
    HasBlocks (solutionSpace Q) (turn a c) h χ := by
  let v (j : Fin r) := restoredMap r ε (chain ℂ j (h j - 1))
  apply blocks_of_tops Q a hc hχ v
  · intro j hj
    rw [hv]
    refine ⟨chain ℂ j (h j - 1), Submodule.subset_span ?_, rfl⟩
    exact ⟨⟨j, ⟨h j - 1, by omega⟩⟩, rfl⟩
  · intro j hj
    dsimp only [v]
    rw [restored_power, lower_chain_zero ℂ j _ _ (by have := hh j; omega) (by omega),
      map_zero]
  · exact fun j _ => hs j _
  · have hbottom := hi.map' (restoreLinear r)
      (LinearMap.ker_eq_bot.mpr (restore_injective r))
    have hlead (j : BottomIndex h) :
        ∃ b : ℂ, b ≠ 0 ∧ (logLinear ^ (h j.val - 1)) (v j.val) =
          b • restoredMap r ε (bottom ℂ j.val) := by
      obtain ⟨b,hb,he⟩ := lower_chain_top ℂ j.val (h j.val - 1)
        (by have := hh j.val; have := j.prop; omega)
      refine ⟨b, hb, ?_⟩
      dsimp only [v]
      rw [restored_power, he, map_smul]
    choose b hb he using hlead
    simp_rw [he]
    exact hbottom.units_smul (fun j => Units.mk0 (b j) (hb j))
  · rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hd

/-- On the full ordinary kernel, the Jordan blocks have eigenvalue one
and sizes `r - 1 - 2j` for the even indices `2j < r - 1`. -/
theorem ordinary_blocks (hr : 2 ≤ r) {c : ℂ} (hc : c ≠ 0)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ (r+1)^2/8)
    (hf : applyOperator Q (seed r 1) = 0) :
    HasBlocks (solutionSpace Q) (turn 1 c) (@ordinaryHeight r) (fun _ => 1) := by
  have hQ := ordinary_kernel hr Q hne ho hf
  have := (dimension_bound hne ho).1
  rw [ordinaryHeight_eq]
  apply restored_blocks (symmetricRemaining_le r) Q 1 1 hc (fun _ => one_ne_zero)
  · rw [hQ, restoredProductSpace, symmetric_power_eq_chainSpan]
    rfl
  · intro j k
    rw [scaleX_one, one_smul]
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let f : BottomIndex (symmetricRemaining (s+1) (s+1)) → EvenIndex (s+1) :=
      fun j => ⟨j.val, by
        have hj := j.prop
        unfold symmetricRemaining at hj
        split at hj
        · assumption
        · omega⟩
    exact (ordinary_bottom_images_linearIndependent s).comp f (fun _ _ h =>
      Subtype.ext (congrArg (fun i : EvenIndex (s+1) => i.val) h))
  · rw [hQ]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [restoredProductSpace_finrank]
    exact ChainDimensions.symmetric_sum (s+1)

/-- For a single circuit in the alternating variable the block indexed
by `j` has eigenvalue `(-1)^j` and size `r - 1 - 2j` for every
`2j < r - 1`. This retains the nontrivial deck involution. -/
theorem alternating_blocks (hr : 2 ≤ r) {c : ℂ} (hc : c ≠ 0)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ r^2/4)
    (hf : applyOperator Q (seed r (-1)) = 0) :
    HasBlocks (solutionSpace Q) (turn (-1) c) (@alternatingHeight r)
      (fun j => (-1 : ℂ) ^ j.val) := by
  have hQ := alternating_kernel hr Q hne ho hf
  have := (dimension_bound hne ho).1
  rw [alternatingHeight_eq]
  apply restored_blocks (fun _ => Nat.sub_le _ _) Q (-1) (-1) hc
    (fun _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · rw [hQ, restoredAlternatingProductSpace, range_power_eq_chain_span]
    rfl
  · exact alternating_parity
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let f : BottomIndex (remainingHeights (s+1) (s+1)) → SurvivingIndex (s+1) (s+1) :=
      fun j => ⟨j.val, by have := j.prop; unfold remainingHeights at this; omega⟩
    exact (alternating_surviving_images_linearIndependent s).comp f (fun _ _ h =>
      Subtype.ext (congrArg (fun i : SurvivingIndex (s+1) (s+1) => i.val) h))
  · rw [hQ]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [restoredAlternatingProductSpace_finrank]
    exact ChainDimensions.tensor_sum (s+1)

/-- The manuscript's two formal monodromy substitutions at zero, in the
respective full sharp-order Euler kernels. -/
theorem formal_monodromy {d' : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ (r+1)^2/8)
    (hf : applyOperator Q (seed r 1) = 0)
    (R : Fin (d'+1) → ℂ[X]) (hne' : R ≠ 0)
    (ho' : ∀ j, (R j).natDegree ≤ r^2/4)
    (hf' : applyOperator R (seed r (-1)) = 0) :
    HasBlocks (solutionSpace Q) (turn 1 (2 * Real.pi * Complex.I)) (@ordinaryHeight r)
      (fun _ => 1) ∧
    HasBlocks (solutionSpace R) (turn (-1) (Real.pi * Complex.I)) (@alternatingHeight r)
      (fun j => (-1 : ℂ) ^ j.val) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact ⟨ordinary_blocks hr (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
    Q hne ho hf, alternating_blocks hr (mul_ne_zero hp Complex.I_ne_zero) R hne' ho' hf'⟩

end
end BinomialPowerSums.SeedJordan
