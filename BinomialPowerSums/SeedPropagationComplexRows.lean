import BinomialPowerSums.SeedPropagationRealification

/-!
# Complex cyclic rows in the doubled real system

Lift each constant multiple of a jet row to the real visible subspace
and then assemble the polynomial operator there. Its intersection with
the pulled-back relation space is zero.
-/

namespace BinomialPowerSums.SeedPropagation.Realification

open Matrix Polynomial Finset
noncomputable section

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
  {N : Submodule ℂ[X] (ι → ℂ[X])} {g : ι → ℕ} {r : ℕ}

theorem connection_C_smul (M T : Matrix ι ι ℂ) (a : ℂ) (p : ι → ℂ[X]) :
    connection M T (C a • p) = C a • connection M T p := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, connection, derivative_mul, derivative_C]
  rw [mul_add (C a), Finset.mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

theorem operatorRow_zero
    (h : Stable (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) N)
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (i : ι) (hi : ∀ b : Bool, ∀ c : ι × Bool → ℝ, (fun j => C (c j)) ∈ pre N → c (i,b) = 0)
    {d : ℕ} (Q : Fin (d+1) → ℂ[X])
    (hp : operatorRow (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) i Q ∈ N) :
    operatorRow (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) i Q = 0 := by
  let U := visible (fun j => g j.1) (pre N)
  let V := coefficientModule U
  let D := connection (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
  have he (b : Bool) : Pi.single (i,b) (1 : ℝ[X]) ∈ V := by
    intro n
    have hcoeff : (fun j => ((Pi.single (i,b) 1 : ι × Bool → ℝ[X]) j).coeff n) =
        (1 : ℝ[X]).coeff n • Pi.single (i,b) (1 : ℝ) := by
      funext j
      by_cases hj : j = (i,b)
      · simp [hj]
      · simp [hj]
    rw [hcoeff]
    exact U.smul_mem _ (visible_single _ (hi b))
  have hv (a : ℂ) (k : ℕ) : ∃ v ∈ V, join v = C a • D^[k] (Pi.single i 1) := by
    induction k with
    | zero =>
      refine ⟨_, V.add_mem (V.smul_mem (C a.re) (he true)) (V.smul_mem (C a.im) (he false)), ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        have ha : C (a.re : ℂ) + C (a.im : ℂ) * C Complex.I = C a := by
          rw [← map_mul, ← map_add, Complex.re_add_im]
        simp [join_apply, ofR_C, mul_comm (C Complex.I), ha]
      · simp [join_apply, hj]
    | succ k ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      refine ⟨_, connection_mem ((stable h).visible_shifts (grading hg) (normal hn)) hv, ?_⟩
      rw [join_connection, hv', connection_C_smul, Function.iterate_succ_apply']
  choose v hv hv' using hv
  let w := ∑ j : Fin (d+1), (X ^ j.val : ℝ[X]) •
    ∑ k ∈ (Q j).support, v ((Q j).coeff k) k
  have hw : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (V.sum_mem fun k _ => hv _ k)
  have hrow : join w = operatorRow (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) i Q := by
    simp only [w, map_sum, join_smul, map_pow, ofR_X, hv', D, operatorRow, Polynomial.sum_def]
  have hw' : w ∈ pre N := by
    change join w ∈ N
    rwa [hrow]
  have hz : w = 0 := by
    funext j
    ext n
    rw [Pi.zero_apply, coeff_zero]
    exact congrFun (visible_disjoint (hw n) ((stable h).coefficient
      (grading hg) (normal hn) _ hw' n)) j
  rw [← hrow, hz, map_zero]

end
end BinomialPowerSums.SeedPropagation.Realification
