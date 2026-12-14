import BinomialPowerSums.NilpotentChainTop
import BinomialPowerSums.FrobeniusVariationIndependence
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Regular unipotent chains after taking positive powers

On a chain of length `q+1`, the top variation of the `m`th power is
multiplied by `m^q`. In characteristic zero, a full single Jordan chain
therefore remains full under every positive power. In particular,
disjoint invariant subspaces for such a power cannot both be nonzero.
-/

namespace BinomialPowerSums.NilpotentChain

open Function
noncomputable section

variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]

private def delta (T : V →ₗ[C] V) (x : V) : V := T x - x

private theorem delta_commute (T : V →ₗ[C] V) (m : ℕ) :
    Function.Commute (delta T) (delta (T^m)) := by
  intro x
  unfold delta
  rw [map_sub,map_sub,← Module.End.mul_apply,← Module.End.mul_apply,
    ← pow_succ',← pow_succ]
  abel

private theorem delta_power_fixed {T : V →ₗ[C] V} {x : V}
    (hx : delta T x = 0) (m : ℕ) : delta (T^m) x = 0 := by
  rw [delta,Module.End.pow_apply,Function.iterate_fixed (sub_eq_zero.mp hx),sub_self]

private theorem delta_power_square_zero {T : V →ₗ[C] V} {x : V}
    (hx : delta T (delta T x) = 0) (m : ℕ) :
    delta (T^m) x = (m : C) • delta T x := by
  induction m with
  | zero => simp [delta]
  | succ m ih =>
    have hf : (T^m) (delta T x) = delta T x :=
      sub_eq_zero.mp (delta_power_fixed hx m)
    rw [delta,map_sub] at hf
    rw [delta,pow_succ,Module.End.mul_apply,
      ← sub_add_sub_cancel _ ((T^m) x) x,hf]
    change delta T x + delta (T^m) x = _
    rw [ih,Nat.cast_succ,add_smul,one_smul,add_comm]

private theorem delta_power_top {T : V →ₗ[C] V} {x : V} {q : ℕ}
    (hx : (delta T)^[q+1] x = 0) (m : ℕ) :
    (delta (T^m))^[q] x = (m : C)^q • (delta T)^[q] x := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply'] at hx
    have hm : (delta T)^[q+1] (delta (T^m) x) = 0 := by
      rw [(delta_commute T m).iterate_left (q+1) x]
      exact delta_power_fixed hx m
    rw [iterate_succ_apply,ih hm,(delta_commute T m).iterate_left q x]
    rw [iterate_succ_apply'] at hx ⊢
    rw [delta_power_square_zero hx m,pow_succ,mul_smul]

/-- Taking a power scales the highest surviving variation by exactly
the corresponding power of its exponent. -/
theorem power_top {T : V →ₗ[C] V} {x : V} {q : ℕ}
    (hx : ((T-1)^(q+1)) x = 0) (m : ℕ) :
    (((T^m)-1)^q) x = (m : C)^q • ((T-1)^q) x := by
  have hd (A : V →ₗ[C] V) : delta A = ⇑(A-1) := by
    funext v
    rfl
  have hdelta : (delta T)^[q+1] x = 0 := by
    simpa only [Module.End.pow_apply,hd] using hx
  simpa only [Module.End.pow_apply,hd] using delta_power_top hdelta m

/-- Nilpotence on an individual vector is preserved by powers. -/
theorem power_zero {T : V →ₗ[C] V} {x : V} {q : ℕ}
    (hx : ((T-1)^(q+1)) x = 0) (m : ℕ) : (((T^m)-1)^(q+1)) x = 0 := by
  have hz : ((T-1)^((q+1)+1)) x = 0 :=
    Module.End.pow_map_zero_of_le (by omega) hx
  rw [power_top hz m,hx,smul_zero]

/-- A positive power preserves the nonzero end of a chain in
characteristic zero. -/
theorem power_top_ne_zero [CharZero C] {T : V →ₗ[C] V} {x : V} {q m : ℕ}
    (hx : ((T-1)^(q+1)) x = 0) (hne : ((T-1)^q) x ≠ 0) (hm : 0 < m) :
    (((T^m)-1)^q) x ≠ 0 := by
  rw [power_top hx m]
  exact smul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')) hne

/-- A full regular unipotent chain remains a basis after any positive
power of the unipotent transformation. -/
theorem power_chain_span [CharZero C] [FiniteDimensional C V]
    (T : V →ₗ[C] V) (q : ℕ) (x : V)
    (hdim : Module.finrank C V = q+1)
    (hx : ((T-1)^(q+1)) x = 0) (hne : ((T-1)^q) x ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    Submodule.span C (Set.range
      (fun i : Fin (q+1) => (((T^m)-1)^i.val) x)) = ⊤ := by
  apply (FrobeniusVariations.nilpotent_chain_independent ((T^m)-1) q x
    (power_zero hx m) (power_top_ne_zero hx hne hm)).span_eq_top_of_card_eq_finrank
  rw [Fintype.card_fin,hdim]

/-- Two disjoint subspaces invariant under the same positive power of
a regular unipotent transformation cannot both be nonzero. -/
theorem disjoint_invariant_power [CharZero C] [FiniteDimensional C V]
    (T : V →ₗ[C] V) (q : ℕ) (x : V)
    (hdim : Module.finrank C V = q+1)
    (hx : ((T-1)^(q+1)) x = 0) (hne : ((T-1)^q) x ≠ 0)
    (m : ℕ) (hm : 0 < m) (S U : Submodule C V)
    (hS : ∀ x ∈ S, (T^m) x ∈ S) (hU : ∀ x ∈ U, (T^m) x ∈ U)
    (hdisj : S ⊓ U = ⊥) : S = ⊥ ∨ U = ⊥ := by
  apply disjoint_invariant ((T^m)-1) q x
    (power_zero hx m) (power_top_ne_zero hx hne hm)
    (power_chain_span T q x hdim hx hne m hm) S U
  · intro x hx
    exact S.sub_mem (hS x hx) hx
  · intro x hx
    exact U.sub_mem (hU x hx) hx
  · exact hdisj

/-- A regular unipotent transformation cannot permute a finite family
of more than one pairwise disjoint nonzero subspace. No assumption that
the individual subspaces are fixed by the transformation is needed. -/
theorem finite_permutation_subsingleton [CharZero C] [FiniteDimensional C V]
    (T : V →ₗ[C] V) (q : ℕ) (x : V)
    (hdim : Module.finrank C V = q+1)
    (hx : ((T-1)^(q+1)) x = 0) (hne : ((T-1)^q) x ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule C V) (p : Equiv.Perm ι)
    (hT : ∀ i v, v ∈ S i → T v ∈ S (p i))
    (hdisj : ∀ i j, i ≠ j → S i ⊓ S j = ⊥)
    (hS : ∀ i, S i ≠ ⊥) : Subsingleton ι := by
  have hiter (n : ℕ) (i : ι) (v : V) (hv : v ∈ S i) :
      (T^n) v ∈ S ((p^n) i) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [pow_succ' T n,Module.End.mul_apply,pow_succ' p n]
      exact hT ((p^n) i) ((T^n) v) ih
  let m := Fintype.card (Equiv.Perm ι)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨1⟩
  have hp : p^m = 1 := pow_card_eq_one
  have hstab (i : ι) (v : V) (hv : v ∈ S i) : (T^m) v ∈ S i := by
    have h := hiter m i v hv
    simpa only [hp,Equiv.Perm.one_apply] using h
  refine ⟨fun i j => ?_⟩
  by_contra hij
  rcases disjoint_invariant_power T q x hdim hx hne m hm (S i) (S j)
    (hstab i) (hstab j) (hdisj i j hij) with hi | hj
  · exact hS i hi
  · exact hS j hj

end
end BinomialPowerSums.NilpotentChain
