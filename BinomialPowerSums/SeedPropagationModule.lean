import BinomialPowerSums.SeedPropagationMinors
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Saturated polynomial relation modules are constant

A polynomial submodule stable under the jet connection and saturated
with respect to `X` has a basis independent after reduction modulo `X`.
The maximal-minor argument then shows that every individual coefficient
of every relation is itself a constant relation.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset Polynomial Module
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def connection (A B : Matrix ι ι K) (p : ι → K[X]) (k : ι) : K[X] :=
  X * derivative (p k) + ∑ l, (C (A k l) * p l + C (B k l) * (X * p l))

/-- These two conditions hold for kernels of evaluations on horizontal
formal jets. Only saturation at the origin is needed. -/
structure Stable (A B : Matrix ι ι K) (N : Submodule K[X] (ι → K[X])) : Prop where
  saturated : ∀ p, (X : K[X]) • p ∈ N → p ∈ N
  closed : ∀ p ∈ N, connection A B p ∈ N

variable {N : Submodule K[X] (ι → K[X])} {A B : Matrix ι ι K} {m : ℕ}

def rows (b : Basis (Fin m) K[X] N) : Matrix (Fin m) ι K[X] :=
  Matrix.of fun j => (b j).val

omit [Fintype ι] in
theorem rows_repr (b : Basis (Fin m) K[X] N) (p : N) (k : ι) :
    ∑ j, b.repr p j * rows b j k = p.val k := by
  have he := congrArg (fun u : ι → K[X] => u k) (congrArg N.subtype (b.sum_repr p))
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, rows, Matrix.of_apply] using he

theorem Stable.rows_stable (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    ∃ Q, StableRows A B (rows b) Q := by
  let D : Fin m → N := fun i => ⟨_, h.closed _ (b i).prop⟩
  refine ⟨Matrix.of fun i j => b.repr (D i) j, fun i k => ?_⟩
  exact (rows_repr b (D i) k).symm

theorem Stable.independent (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    LinearIndependent K (fun i k => (rows b i k).coeff 0) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : N := ∑ i, C (c i) • b i
  have hd (k : ι) : X ∣ p.val k := by
    rw [X_dvd_iff]
    have hk := congrFun hc k
    change (N.subtype (∑ i, C (c i) • b i) k).coeff 0 = 0
    simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, finsetSum_coeff, coeff_C_mul, rows,
      Matrix.of_apply, Pi.zero_apply] using hk
  choose t ht using hd
  have he : p.val = (X : K[X]) • t := funext ht
  have htN : t ∈ N := h.saturated t (he ▸ p.prop)
  have he' : p = (X : K[X]) • (⟨t, htN⟩ : N) := Subtype.ext he
  intro i
  have hp : b.repr p i = C (c i) := by simp [p, Finsupp.single_apply]
  rw [he', map_smul, Finsupp.smul_apply, smul_eq_mul] at hp
  simpa only [coeff_C_zero, coeff_X_mul_zero] using congrArg (fun f : K[X] => f.coeff 0) hp.symm

theorem Stable.nonzero_minor (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    ∃ a, (minor (rows b) a).coeff 0 ≠ 0 := by
  classical
  let M : Matrix (Fin m) ι K := Matrix.of fun i k => (rows b i k).coeff 0
  have hi : LinearIndependent K M.row := h.independent b
  have hr : finrank K (Submodule.span K (Set.range M.col)) = m := by
    rw [← M.rank_eq_finrank_span_cols, hi.rank_matrix, Fintype.card_fin]
  have hs := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [hr] at hs
  obtain ⟨f, hf, _, hli⟩ := hs
  choose a ha using hf
  have hc : LinearIndependent K (M.submatrix id a).col := by
    have he : (M.submatrix id a).col = f := funext ha
    rw [he]
    exact hli
  have hd := ((M.submatrix id a).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hc)).ne_zero
  refine ⟨a, ?_⟩
  rw [minor, coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have he : (evalRingHom (0 : K)).mapMatrix ((rows b).submatrix id a) = M.submatrix id a := by
    ext i j
    simp [M, coeff_zero_eq_eval_zero]
  rwa [he]


omit [Fintype ι] in
/-- The row of minors obtained by replacing one selected column by
each possible column is an actual polynomial relation. -/
theorem minors_mem (b : Basis (Fin m) K[X] N) (a : Fin m → ι) (j : Fin m) :
    (fun k => minor (rows b) (update a j k)) ∈ N := by
  let M := (rows b).submatrix id a
  have he : (fun k => minor (rows b) (update a j k)) =
      ∑ i, M.adjugate j i • (b i).val := by
    funext k
    rw [minor_update, Matrix.cramer_eq_adjugate_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      M, rows, Matrix.of_apply]
  rw [he]
  exact N.sum_mem (fun i _ => N.smul_mem _ (b i).prop)

omit [Fintype ι] in
theorem minors_identity (b : Basis (Fin m) K[X] N) (a : Fin m → ι) (p : N) (k : ι) :
    ∑ j, p.val (a j) * minor (rows b) (update a j k) = minor (rows b) a * p.val k := by
  let M := (rows b).submatrix id a
  let v := fun i => rows b i k
  calc
    _ = ∑ j, (∑ i, b.repr p i * M i j) * (M.cramer v j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [minor_update]
      exact congrArg (fun z => z * M.cramer v j) (rows_repr b p (a j)).symm
    _ = ∑ i, b.repr p i * (M *ᵥ M.cramer v) i := by
      simp only [Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Matrix.mulVec_cramer, ← rows_repr b p k, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      exact mul_left_comm _ _ _

/-- Projection to any single coefficient preserves an entire saturated
stable module. No choice of a frame or nonvanishing minors is assumed. -/
theorem Stable.coefficient [LinearOrder K] [IsStrictOrderedRing K]
    {g : ι → ℕ} {r : ℕ} (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (p : ι → K[X]) (hp : p ∈ N) (n : ℕ) :
    (fun k => C ((p k).coeff n)) ∈ N := by
  classical
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun K[X] ι) N
  obtain ⟨Q, hQ⟩ := h.rows_stable b
  obtain ⟨a, ha⟩ := h.nonzero_minor b
  have hm := (hQ.constant_minors hg hn ⟨a, ha⟩).2
  let w := fun u => (minor (rows b) u).coeff 0
  have hw (u : Fin m → ι) : minor (rows b) u = C (w u) := hm u
  let d := w a
  have he : (fun k => C ((p k).coeff n)) =
      C d⁻¹ • ∑ j, C ((p (a j)).coeff n) • (fun k => minor (rows b) (update a j k)) := by
    funext k
    have hc := congrArg (fun f : K[X] => f.coeff n) (minors_identity b a ⟨p, hp⟩ k)
    simp only [hw, finsetSum_coeff, coeff_mul_C, coeff_C_mul] at hc
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hw, ← map_mul, ← map_sum]
    apply congrArg C
    rw [hc, ← mul_assoc, inv_mul_cancel₀ (show w a ≠ 0 from ha), one_mul]
  rw [he]
  exact N.smul_mem _ (N.sum_mem fun j _ => N.smul_mem _ (minors_mem b a j))

end
end BinomialPowerSums.SeedPropagation
