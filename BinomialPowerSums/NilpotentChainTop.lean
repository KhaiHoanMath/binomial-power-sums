import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

/-!
# The common last vector of a nilpotent chain

Every nonzero vector in the span of a finite nilpotent chain reaches a
nonzero multiple of the chain's last vector. The number of applications
is bounded by the chain length minus one. The proof selects the first
nonzero coordinate and works in arbitrary dimension, rather than
separating each possible rank into cases.
-/

namespace BinomialPowerSums.NilpotentChain

noncomputable section

variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]

/-- A nonzero vector in one full nilpotent chain has a common nonzero
last image. No nilpotence assumption on vectors outside the chain is
needed. -/
theorem common_top (T : V →ₗ[C] V) (q : ℕ) (v : V)
    (hz : (T^(q+1)) v = 0) (hn : (T^q) v ≠ 0)
    (x : V) (hx : x ∈ Submodule.span C
      (Set.range (fun i : Fin (q+1) => (T^i.val) v))) (hne : x ≠ 0) :
    ∃ (n : ℕ) (c : C), n ≤ q ∧ c ≠ 0 ∧
      (T^n) x = c • (T^q) v ∧ (T^n) x ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp hx
  have hex : ∃ i : Fin (q+1), a i ≠ 0 := by
    by_contra h
    have hz' : ∀ i, a i = 0 := by simpa only [not_exists,not_not] using h
    apply hne
    rw [← ha]
    simp only [hz',zero_smul,Finset.sum_const_zero]
  let S : Finset (Fin (q+1)) := Finset.univ.filter (fun i => a i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S Fin.val hs
  have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
  have htop : (T^(q-i.val)) x = a i • (T^q) v := by
    rw [← ha,map_sum]
    calc
      (∑ j, (T^(q-i.val)) (a j • (T^j.val) v)) =
          (T^(q-i.val)) (a i • (T^i.val) v) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          by_cases haj : a j = 0
          · simp [haj]
          have hij : i.val ≤ j.val :=
            hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,haj⟩)
          have hijne : i.val ≠ j.val := by
            intro h
            exact hji (Fin.ext h.symm)
          rw [map_smul,← Module.End.mul_apply,← pow_add]
          rw [Module.End.pow_map_zero_of_le (by omega) hz,smul_zero]
        · simp
      _ = a i • (T^q) v := by
        rw [map_smul,← Module.End.mul_apply,← pow_add,
          Nat.sub_add_cancel (by omega : i.val ≤ q)]
  exact ⟨q-i.val,a i,Nat.sub_le _ _,hai,htop,
    by rw [htop]; exact smul_ne_zero hai hn⟩

/-- Every nonzero invariant subspace of one full nilpotent chain contains
its last vector. -/
theorem top_mem_of_invariant (T : V →ₗ[C] V) (q : ℕ) (v : V)
    (hz : (T^(q+1)) v = 0) (hn : (T^q) v ≠ 0)
    (hspan : Submodule.span C
      (Set.range (fun i : Fin (q+1) => (T^i.val) v)) = ⊤)
    (S : Submodule C V) (hS : ∀ x ∈ S, T x ∈ S) (hne : S ≠ ⊥) :
    (T^q) v ∈ S := by
  obtain ⟨x,hx,hxne⟩ := S.ne_bot_iff.mp hne
  have hm : x ∈ Submodule.span C
      (Set.range (fun i : Fin (q+1) => (T^i.val) v)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨n,c,_,hc,he,_⟩ := common_top T q v hz hn x hm hxne
  have hiter : ∀ n : ℕ, (T^n) x ∈ S := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact hS _ ih
  have hmem := hiter n
  rw [he] at hmem
  exact (Submodule.smul_mem_iff S hc).mp hmem

/-- Two invariant subspaces of one full Jordan chain with zero
intersection cannot both be nonzero. -/
theorem disjoint_invariant (T : V →ₗ[C] V) (q : ℕ) (v : V)
    (hz : (T^(q+1)) v = 0) (hn : (T^q) v ≠ 0)
    (hspan : Submodule.span C
      (Set.range (fun i : Fin (q+1) => (T^i.val) v)) = ⊤)
    (S U : Submodule C V) (hS : ∀ x ∈ S, T x ∈ S)
    (hU : ∀ x ∈ U, T x ∈ U) (hdisj : S ⊓ U = ⊥) :
    S = ⊥ ∨ U = ⊥ := by
  by_cases hSz : S = ⊥
  · exact Or.inl hSz
  right
  by_contra hUz
  have hmem : (T^q) v ∈ S ⊓ U :=
    ⟨top_mem_of_invariant T q v hz hn hspan S hS hSz,
      top_mem_of_invariant T q v hz hn hspan U hU hUz⟩
  rw [hdisj,Submodule.mem_bot] at hmem
  exact hn hmem

end
end BinomialPowerSums.NilpotentChain
