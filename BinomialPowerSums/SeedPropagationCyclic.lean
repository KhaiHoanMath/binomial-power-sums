import BinomialPowerSums.SeedPropagationModule
import BinomialPowerSums.SeedPropagationNormal

/-!
# Separating the cyclic jet row from the module of relations

Let `N` be a saturated module of polynomial relations, stable under the
connection. We take the orthogonal complement of every homogeneous part
of every constant relation. This complement is stable under the transpose
of the normal total shift. Normality and grading then give stability under
each shift separately.
-/

namespace BinomialPowerSums.SeedPropagation

open Matrix Polynomial Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def layer (g : ι → ℕ) (d : ℤ) (v : ι → K) : ι → K :=
  fun i => if (g i : ℤ) = d then v i else 0

/-- The orthogonal complement of the graded hull of the constant relations. -/
def visible (g : ι → ℕ) (N : Submodule K[X] (ι → K[X])) : Submodule K (ι → K) where
  carrier := {v | ∀ c : ι → K, (fun i => C (c i)) ∈ N → ∀ d, v ⬝ᵥ layer g d c = 0}
  zero_mem' _ _ _ := zero_dotProduct _
  add_mem' hu hv c hc d := by rw [add_dotProduct, hu c hc d, hv c hc d, add_zero]
  smul_mem' a v hv c hc d := by rw [smul_dotProduct, hv c hc d, smul_zero]

variable {A B : Matrix ι ι K} {g : ι → ℕ} {r : ℕ} {N : Submodule K[X] (ι → K[X])}

theorem visible_layer {v : ι → K} (hv : v ∈ visible g N) (d : ℤ) :
    layer g d v ∈ visible g N := by
  intro c hc e
  by_cases h : d = e
  · subst e
    rw [← hv c hc d]
    refine sum_congr rfl fun i _ => ?_
    simp only [layer]
    split <;> simp
  · refine sum_eq_zero fun i _ => ?_
    simp only [layer]
    split_ifs <;> first | omega | simp

theorem layer_shift {M : Matrix ι ι K} {t : ℤ}
    (hm : ∀ i j, M i j ≠ 0 → (g j : ℤ) + t = (g i : ℤ))
    (d : ℤ) (v : ι → K) : M *ᵥ layer g d v = layer g (d+t) (M *ᵥ v) := by
  funext i
  by_cases hi : (g i : ℤ) = d+t
  · simp only [Matrix.mulVec, dotProduct, layer, if_pos hi]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : M i j = 0
    · simp [hj]
    have := hm i j hj
    rw [if_pos (show (g j : ℤ) = d by omega)]
  · simp only [Matrix.mulVec, dotProduct, layer, if_neg hi]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : M i j = 0
    · simp [hj]
    have := hm i j hj
    rw [if_neg (show (g j : ℤ) ≠ d by omega), mul_zero]

theorem Grading.raise_layer (hg : Grading g r A B) (d : ℤ) (v : ι → K) :
    A *ᵥ layer g d v = layer g (d+1) (A *ᵥ v) :=
  layer_shift (fun i j h => by have := hg.raise i j h; omega) d v

theorem Grading.wrap_layer (hg : Grading g r A B) (d : ℤ) (v : ι → K) :
    B *ᵥ layer g d v = layer g (d+(1-(r : ℤ))) (B *ᵥ v) :=
  layer_shift (fun i j h => by have := hg.wrap i j h; omega) d v

theorem visible_single [DecidableEq ι] (i : ι)
    (h : ∀ c : ι → K, (fun j => C (c j)) ∈ N → c i = 0) :
    Pi.single i (1 : K) ∈ visible g N := by
  intro c hc d
  simp [single_dotProduct, layer, h c hc]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem visible_disjoint {v : ι → K} (hv : v ∈ visible g N)
    (hn : (fun i => C (v i)) ∈ N) : v = 0 := by
  funext i
  have hh := hv v hn (g i)
  have h₀ : layer g (g i) v ⬝ᵥ layer g (g i) v = 0 := by
    rw [← hh]
    refine sum_congr rfl fun j _ => ?_
    simp only [layer]
    split <;> simp
  simpa [layer] using congrFun (dotProduct_self_eq_zero.mp h₀) i

theorem Stable.constant_shifts (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B)) (c : ι → K)
    (hc : (fun i => C (c i)) ∈ N) :
    (fun i => C ((A *ᵥ c) i)) ∈ N ∧ (fun i => C ((B *ᵥ c) i)) ∈ N := by
  have he := h.closed _ hc
  constructor
  · simpa only [connection, derivative_C, mul_zero, zero_add, finsetSum_coeff, coeff_add,
      coeff_C_mul, coeff_C_zero, coeff_X_mul_zero, add_zero, Matrix.mulVec, dotProduct] using
      h.coefficient hg hn _ he 0
  · simpa only [connection, derivative_C, mul_zero, zero_add, finsetSum_coeff, coeff_add,
      coeff_C_mul, coeff_C, if_neg one_ne_zero, if_true, coeff_X_mul, Matrix.mulVec, dotProduct] using
      h.coefficient hg hn _ he 1

theorem Stable.visible_shifts (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (v : ι → K) (hv : v ∈ visible g N) :
    A *ᵥ v ∈ visible g N ∧ B *ᵥ v ∈ visible g N := by
  have ht (u : ι → K) (hu : u ∈ visible g N) : (A+B)ᵀ *ᵥ u ∈ visible g N := by
    intro c hc d
    obtain ⟨ha, hb⟩ := h.constant_shifts hg hn c hc
    rw [Matrix.mulVec_transpose, ← dotProduct_mulVec, Matrix.add_mulVec, hg.raise_layer,
      hg.wrap_layer, dotProduct_add, hu _ ha, hu _ hb, add_zero]
  have hm (u : ι → K) (hu : u ∈ visible g N) : (A+B) *ᵥ u ∈ visible g N := by
    have hn' : (A+B)ᵀ * (A+B)ᵀᵀ = (A+B)ᵀᵀ * (A+B)ᵀ := by
      rw [Matrix.transpose_transpose, hn]
    simpa only [Matrix.transpose_transpose] using transpose_invariant hn' _ ht u hu
  have ha : A *ᵥ v ∈ visible g N := by
    intro c hc d
    have hd := hm _ (visible_layer hv (d-1)) c hc d
    rw [Matrix.add_mulVec, hg.raise_layer, hg.wrap_layer, sub_add_cancel] at hd
    rw [← hd]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, layer]
    have := hg.order
    split_ifs <;> first | omega | simp
  refine ⟨ha, ?_⟩
  have hb := (visible g N).sub_mem (hm v hv) ha
  rwa [Matrix.add_mulVec, add_sub_cancel_left] at hb

end
end BinomialPowerSums.SeedPropagation
