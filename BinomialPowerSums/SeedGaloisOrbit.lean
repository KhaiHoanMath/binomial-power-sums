import BinomialPowerSums.SymplecticTransvectionGeneration
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

/-!
# Polynomial restrictions on a unipotent orbit

The span of the points of an invariant set outside any finite union
of hyperplanes is stable under every unipotent in the group. To see
this, separate a hypothetical missing vector by a linear functional
and multiply by the defining equations of the hyperplanes.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Polynomial Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 500000

/-- Unipotence is measured on the underlying endomorphism. -/
def Unipotent (u : V ≃ₗ[ℂ] V) : Prop := IsNilpotent (u.toLinearMap - 1 : End ℂ V)

variable {u : V ≃ₗ[ℂ] V}

private theorem truncated {N : End ℂ V} {d : ℕ} (hd : N^d = 0) (n : ℕ) :
    (N+1)^n = ∑ k ∈ Finset.range d, N^k * (n.choose k : End ℂ V) := by
  rw [(Commute.one_right N).add_pow]
  simp only [one_pow,mul_one]
  rcases le_total (n+1) d with h|h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k),Nat.cast_zero,mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [pow_eq_zero_of_le (le_of_not_gt hk) hd,zero_mul]

/-- Every matrix coefficient of the powers is a polynomial in the exponent. -/
theorem polynomial_bound {F : Type*} [Field F] [CharZero F] {d : ℕ}
    (hd : (u.toLinearMap - 1 : End ℂ V)^(d+1) = 0) (x : V) (f : V →+ F) :
    ∃ p : F[X], (∀ n : ℕ, p.eval (n : F) = f ((u^n) x)) ∧ p.natDegree ≤ d ∧
      p.coeff d = f (((u.toLinearMap - 1 : End ℂ V)^d) x) / (d.factorial : F) := by
  let N : End ℂ V := u.toLinearMap - 1
  refine ⟨∑ k ∈ Finset.range (d+1),
    descPochhammer F k * C (f ((N^k) x) / (k.factorial : F)),?_,?_,?_⟩
  · intro n
    have he : (u^n) x = ((N+1)^n) x := by
      simp only [N,sub_add_cancel,LinearEquiv.pow_apply,Module.End.pow_apply]
      rfl
    rw [he,truncated hd,LinearMap.sum_apply,map_sum,eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (k.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [eval_mul,descPochhammer_eval_eq_descFactorial,eval_C,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
      (Nat.cast_commute (n.choose k) (N^k)).eq.symm,
      ← nsmul_eq_mul (n.choose k) (N^k),LinearMap.smul_apply,map_nsmul,nsmul_eq_mul]
    change _ = _ * f ((N^k) x)
    field_simp
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_mul_C_le _ _).trans
      (by rw [descPochhammer_natDegree]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  · rw [finsetSum_coeff,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    · rw [coeff_mul_C,show (descPochhammer F d).coeff d = 1 from
        by simpa only [descPochhammer_natDegree] using (monic_descPochhammer F d).coeff_natDegree,one_mul]
    intro k hk hkd
    rw [coeff_mul_C,coeff_eq_zero_of_natDegree_lt,zero_mul]
    rw [descPochhammer_natDegree]
    have := Finset.mem_range.mp hk
    omega

theorem polynomial (hu : Unipotent u) (x : V) (f : V →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], ∀ n : ℕ, p.eval (n : ℂ) = f ((u^n) x) := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨p,hp,_⟩ := polynomial_bound (u := u) (d := d)
    (by rw [pow_succ,hd,zero_mul]) x f.toAddMonoidHom
  exact ⟨p,hp⟩

variable (G : Subgroup (V ≃ₗ[ℂ] V)) (s : Set V)

/-- Remove finitely many linear hyperplanes. -/
def away (L : List (V →ₗ[ℂ] ℂ)) : Set V :=
  {x ∈ s | ∀ f ∈ L, f x ≠ 0}

private theorem divisor (hu : Unipotent u) (x : V) (L : List (V →ₗ[ℂ] ℂ)) :
    ∃ p : ℂ[X], ∀ n : ℕ, p.eval (n : ℂ) ≠ 0 ↔ ∀ f ∈ L, f ((u^n) x) ≠ 0 := by
  induction L with
  | nil => exact ⟨1,by simp⟩
  | cons f L ih =>
    obtain ⟨p,hp⟩ := polynomial hu x f
    obtain ⟨q,hq⟩ := ih
    refine ⟨p*q,fun n => ?_⟩
    simp only [eval_mul,mul_ne_zero_iff,hp,hq,List.forall_mem_cons]

/-- Although deleting hyperplanes destroys invariance of the set, it
preserves invariance of its span under the unipotent elements. -/
theorem span_stable (hst : ∀ g ∈ G, ∀ x ∈ s, g x ∈ s)
    (ug : u ∈ G) (hu : Unipotent u) (L : List (V →ₗ[ℂ] ℂ)) :
    ∀ x ∈ Submodule.span ℂ (away s L), u x ∈ Submodule.span ℂ (away s L) := by
  let W := Submodule.span ℂ (away s L)
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact W.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact W.smul_mem a hx
  | mem x hx =>
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨p,hp⟩ := polynomial hu x f
    obtain ⟨q,hq⟩ := divisor hu x L
    have hq0 : q ≠ 0 := by
      intro h
      have ht := (hq 0).mpr (by rw [pow_zero]; exact hx.2)
      exact ht (by rw [h,eval_zero])
    have he : p*q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
      rintro _ ⟨n,rfl⟩
      change (p*q).eval (n : ℂ) = (0 : ℂ[X]).eval (n : ℂ)
      rw [eval_mul,hp,eval_zero]
      by_cases hqn : q.eval (n : ℂ) = 0
      · rw [hqn,mul_zero]
      apply mul_eq_zero_of_left
      exact hker (Submodule.subset_span
        (show (u^n) x ∈ away s L from ⟨hst _ (G.pow_mem ug n) x hx.1,(hq n).mp hqn⟩))
    have h1 := hp 1
    rw [pow_one,(mul_eq_zero.mp he).resolve_right hq0,eval_zero] at h1
    exact hf h1.symm

end
end BinomialPowerSums.UnipotentOrbit
