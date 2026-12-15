import BinomialPowerSums.SeedJordanRepresentation
import BinomialPowerSums.SeedJordanKernel

/-!
# The multiplier of the formal turn

The longest chain is unique and has eigenvalue one. Its bottom can
pair only with the top of the same chain under a nondegenerate
similitude form. Thus the multiplier is one. This proves the last
linear-algebra step of the descent from the quadratic cover and
also determines the sign of a preserved form, when one exists.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan
noncomputable section
set_option maxHeartbeats 600000

variable {n r : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ}
  {F : LinearMap.BilinForm ℂ (Fin n → ℂ)} {c : ℂ}

private def Steps (A : Matrix (Fin n) (Fin n) ℂ) (χ : Fin r → ℂ)
    (w : Basis (Index h) ℂ (Fin n → ℂ)) : Prop :=
  ∀ (j : Fin r) (k : Fin (h j)),
    A.mulVec (w ⟨j,k⟩) = χ j • w ⟨j,k⟩ +
      if hp : 0 < k.val then w ⟨j,⟨k.val - 1, by omega⟩⟩ else 0

variable {w : Basis (Index h) ℂ (Fin n → ℂ)} {s : Fin r}

private theorem Steps.zero (hw : Steps A χ w) (j : Fin r) (hj : 0 < h j) :
    A.mulVec (w ⟨j,⟨0,hj⟩⟩) = χ j • w ⟨j,⟨0,hj⟩⟩ := by
  simpa using hw j ⟨0,hj⟩

private theorem Steps.succ (hw : Steps A χ w) (j : Fin r) (i : ℕ) (hi : i+1 < h j) :
    A.mulVec (w ⟨j,⟨i+1,hi⟩⟩) =
      χ j • w ⟨j,⟨i+1,hi⟩⟩ + w ⟨j,⟨i,by omega⟩⟩ := by
  simpa using hw j ⟨i+1,hi⟩

private theorem Steps.off_eigenvalue (hw : Steps A χ w)
    (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = c * F u v)
    (hs : 0 < h s) (hχ : χ s = 1) (j : Fin r) (hj : χ j ≠ c)
    (k : ℕ) (hk : k < h j) : F (w ⟨s,⟨0,hs⟩⟩) (w ⟨j,⟨k,hk⟩⟩) = 0 := by
  induction k with
  | zero =>
    have he := hF (w ⟨s,⟨0,hs⟩⟩) (w ⟨j,⟨0,hk⟩⟩)
    rw [hw.zero, hw.zero, hχ, one_smul, map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
      (sub_ne_zero.mpr hj)
  | succ k ih =>
    have he := hF (w ⟨s,⟨0,hs⟩⟩) (w ⟨j,⟨k+1,hk⟩⟩)
    rw [hw.zero, hw.succ, hχ, one_smul, map_add, map_smul, smul_eq_mul, ih, add_zero] at he
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
      (sub_ne_zero.mpr hj)

private theorem Steps.below_antidiagonal (hw : Steps A χ w)
    (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = c * F u v)
    (hχ : χ s = 1) (j : Fin r) (hj : χ j = c) (hc : c ≠ 0)
    (k i : ℕ) (hk : k < h j) (hi : i < h s) (ht : i+k+1 < h s) :
    F (w ⟨s,⟨i,hi⟩⟩) (w ⟨j,⟨k,hk⟩⟩) = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hc
  induction k generalizing i with
  | zero =>
    have he := hF (w ⟨s,⟨i+1,by omega⟩⟩) (w ⟨j,⟨0,hk⟩⟩)
    rw [hw.succ, hw.zero, hχ, hj, one_smul, map_add, LinearMap.add_apply,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
    linear_combination he
  | succ k ih =>
    have he := hF (w ⟨s,⟨i+1,by omega⟩⟩) (w ⟨j,⟨k+1,hk⟩⟩)
    simp only [hw.succ, hχ, hj, one_smul, map_add, LinearMap.add_apply,
      map_smul, smul_eq_mul] at he
    have h₁ := (mul_eq_zero.mp (ih (i+1) (by omega) (by omega) (by omega))).resolve_left hc
    have h₂ := (mul_eq_zero.mp (ih i (by omega) hi (by omega))).resolve_left hc
    rw [h₁,h₂] at he
    linear_combination he

/-- An operator with a unique longest block at eigenvalue one cannot
be a proper similitude of any nondegenerate form. -/
theorem MatrixBlocks.multiplier_one (hA : MatrixBlocks A h χ)
    (hs : 0 < h s) (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s)
    (hne : ∀ j, χ j ≠ 0) (hn : F.Nondegenerate)
    (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = c * F u v) : c = 1 := by
  obtain ⟨w,hw⟩ := hA
  change Steps A χ w at hw
  by_contra hc
  apply w.ne_zero ⟨s,⟨0,hs⟩⟩
  apply hn.1
  intro v
  rw [← w.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨j,k,hk⟩ _
  rw [map_smul]
  apply smul_eq_zero.mpr; right
  by_cases hj : χ j = c
  · have hjs : j ≠ s := by rintro rfl; exact hc (hj.symm.trans hχ)
    exact hw.below_antidiagonal hF hχ j hj (hj ▸ hne j) k 0 hk hs
      (by have := hmax j hjs; omega)
  · exact hw.off_eigenvalue hF hs hχ j hj k hk

/-- In particular the nontrivial deck transformation in the alternating
turn contributes no similitude multiplier. -/
theorem MatrixBlocks.alternating_multiplier (hr : 2 ≤ r)
    (hA : MatrixBlocks A (@alternatingHeight r) (fun j => (-1 : ℂ) ^ j.val))
    (hn : F.Nondegenerate) (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = c * F u v) : c = 1 := by
  let s : Fin r := ⟨0,by omega⟩
  apply hA.multiplier_one (s := s) _ _ _ (fun _ => pow_ne_zero _ (by simp)) hn hF
  · simp [alternatingHeight,s]; omega
  · exact pow_zero _
  · intro j hj
    have : j.val ≠ 0 := fun he => hj (Fin.ext he)
    simp only [alternatingHeight,s]
    omega

private theorem Steps.top_pair (hw : Steps A χ w) (hs : 0 < h s)
    (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s)
    (hn : F.Nondegenerate) (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = (1:ℂ) * F u v) :
    F (w ⟨s,⟨0,hs⟩⟩) (w ⟨s,⟨h s - 1, by omega⟩⟩) ≠ 0 := by
  intro he
  apply w.ne_zero ⟨s,⟨0,hs⟩⟩
  apply hn.1
  intro v
  rw [← w.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  rintro ⟨j,k,hk⟩ _
  rw [map_smul]
  apply smul_eq_zero.mpr
  right
  by_cases hj : χ j = 1
  · by_cases hk' : k+1 < h s
    · exact hw.below_antidiagonal hF hχ j hj one_ne_zero k 0 hk hs (by omega)
    · have hjs : j = s := by
        by_contra hh
        have := hmax j hh
        omega
      subst j
      have hk'' : k = h s - 1 := by omega
      subst k
      exact he
  · exact hw.off_eigenvalue hF hs hχ j hj k hk

private theorem Steps.antidiagonal (hw : Steps A χ w) (hs : 0 < h s)
    (hχ : χ s = 1) (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = (1:ℂ) * F u v)
    (i k : ℕ) (hi : i < h s) (hk : k < h s) (ht : i+k+1 = h s) :
    F (w ⟨s,⟨i,hi⟩⟩) (w ⟨s,⟨k,hk⟩⟩) =
      (-1 : ℂ) ^ i * F (w ⟨s,⟨0,hs⟩⟩) (w ⟨s,⟨h s - 1, by omega⟩⟩) := by
  induction i generalizing k with
  | zero =>
    have hk' : k = h s - 1 := by omega
    subst k
    rw [pow_zero, one_mul]
  | succ i ih =>
    have he := hF (w ⟨s,⟨i+1,hi⟩⟩) (w ⟨s,⟨k+1,by omega⟩⟩)
    simp only [hw.succ, hχ, one_smul, map_add, LinearMap.add_apply, one_mul] at he
    rw [hw.below_antidiagonal hF hχ s hχ one_ne_zero k i hk (by omega) (by omega),
      ih (k+1) (by omega) (by omega) (by omega)] at he
    rw [pow_succ]
    linear_combination he

/-- The parity of the unique longest block determines the symmetry
sign of a preserved nondegenerate form. -/
theorem MatrixBlocks.symmetry_sign (hA : MatrixBlocks A h χ)
    (hs : 0 < h s) (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s)
    (hn : F.Nondegenerate) (hF : ∀ u v, F (A.mulVec u) (A.mulVec v) = F u v)
    (hflip : ∀ u v, F v u = c * F u v) : c = (-1 : ℂ) ^ (h s - 1) := by
  obtain ⟨w,hw⟩ := hA
  change Steps A χ w at hw
  have h₁ (u v) : F (A.mulVec u) (A.mulVec v) = (1:ℂ) * F u v := by
    rw [one_mul, hF]
  apply mul_right_cancel₀ (hw.top_pair hs hχ hmax hn h₁)
  rw [← hflip]
  exact hw.antidiagonal hs hχ h₁ (h s-1) 0 (by omega) hs (by omega)

/-- A longest-chain pair detects a nondegenerate fixed form. -/
theorem MatrixBlocks.detect_pair (hA : MatrixBlocks A h χ)
    (hs : 0 < h s) (hχ : χ s = 1) (hmax : ∀ j, j ≠ s → h j < h s) :
    ∃ u v : Fin n → ℂ, ∀ G : LinearMap.BilinForm ℂ (Fin n → ℂ),
      G.Nondegenerate → (∀ x y, G (A.mulVec x) (A.mulVec y) = G x y) → G u v ≠ 0 := by
  obtain ⟨w,hw⟩ := hA
  change Steps A χ w at hw
  refine ⟨w ⟨s,⟨0,hs⟩⟩, w ⟨s,⟨h s-1,by omega⟩⟩, fun G hG hi =>
    hw.top_pair hs hχ hmax hG (fun u v => ?_)⟩
  rw [one_mul, hi]

end
end BinomialPowerSums.SeedGalois
