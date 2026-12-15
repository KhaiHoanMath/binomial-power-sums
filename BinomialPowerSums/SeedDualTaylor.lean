import BinomialPowerSums.HigherRegularSingular

/-!
# Lower bound for Taylor solutions in the resonant case

Beyond the last possible resonance the triangular recurrence is
nonsingular. On the finite initial segment at least d coordinates
remain free since the first d rows vanish. This argument also works
when more than one diagonal entry is zero.
-/

namespace BinomialPowerSums.SeedDual

open Module Polynomial RegularSingular
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type*} [Field K]

private def truncate (N : ℕ) : (Fin N → K) →ₗ[K] (ℕ → K) where
  toFun a k := if h : k < N then a ⟨k,h⟩ else 0
  map_add' a b := by
    funext k
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c a := by
    funext k
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

private def constraints (q : ℕ → Polynomial K) (d m : ℕ) :
    (Fin (d+m) → K) →ₗ[K] (Fin m → K) where
  toFun a i := action q (truncate _ a) (d+i.val)
  map_add' a b := by simp [map_add]; rfl
  map_smul' c a := by simp [map_smul]; rfl

private theorem solution (q : ℕ → Polynomial K) (d m : ℕ)
    (hq : ∀ n < d, ∀ i ≤ n, (q (n-i)).eval (i:K) = 0)
    (hd : ∀ n ≥ d+m, (q 0).eval (n : K) ≠ 0)
    (a : Fin (d+m) → K) (ha : a ∈ (constraints q d m).ker) :
    action q (solve q (d+m) a 0) = 0 := by
  funext n
  by_cases hn : n < d
  · exact action_initial q d hq _ n hn
  by_cases h : n < d+m
  · let i : Fin m := ⟨n-d,by omega⟩
    have he := congrFun (LinearMap.mem_ker.mp ha) i
    change action q (truncate _ a) (d + (n-d)) = 0 at he
    rw [show d+(n-d) = n by omega] at he
    refine Eq.trans ?_ he
    change (∑ k : Fin (n+1), (q (n-k.val)).eval (k.val : K) *
      solve q (d+m) a 0 k.val) = ∑ k : Fin (n+1), (q (n-k.val)).eval (k.val : K) *
      truncate _ a k.val
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val < d+m := by omega
    rw [solve,dif_pos hk]
    simp [truncate,hk]
  · have hs : solve q (d+m) a 0 n =
        (0 - ∑ k : Fin n, (q (n-k.val)).eval (k.val : K) * solve q (d+m) a 0 k.val) /
          (q 0).eval (n : K) := by rw [solve, dif_neg h]; rfl
    rw [action_split,hs,mul_div_cancel₀ _ (hd n (by omega)),Pi.zero_apply]
    ring

theorem taylor_solutions_after (q : ℕ → Polynomial K) (d m : ℕ)
    (hq : ∀ n < d, ∀ i ≤ n, (q (n-i)).eval (i:K) = 0)
    (hd : ∀ n ≥ d+m, (q 0).eval (n : K) ≠ 0) :
    ∃ y : Fin d → ℕ → K, LinearIndependent K y ∧ ∀ i, action q (y i) = 0 := by
  let A := constraints q d m
  have hk : d ≤ finrank K A.ker := by
    have h := A.finrank_range_add_finrank_ker
    have e := Submodule.finrank_le A.range
    simp only [Module.finrank_pi,Fintype.card_fin] at h e
    omega
  let b := Module.finBasis K A.ker
  let j : Fin d → Fin (finrank K A.ker) := Fin.castLE hk
  have hj : Function.Injective j := fun _ _ he => Fin.ext (congrArg (fun k : Fin (finrank K A.ker) => k.val) he)
  let x := fun i => (b (j i)).val
  have hi : LinearIndependent K x :=
    (b.linearIndependent.map' A.ker.subtype A.ker.ker_subtype).comp j hj
  refine ⟨fun i => solve q (d+m) (x i) 0,?_,fun i => solution q d m hq hd _ (b (j i)).prop⟩
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  apply hi c
  funext n
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,solve_initial] using congrFun hc n.val

theorem taylor_solutions (q : ℕ → Polynomial K) (d : ℕ)
    (hq : ∀ n < d, ∀ i ≤ n, (q (n-i)).eval (i:K) = 0)
    (hd : ∃ m : ℕ, ∀ n ≥ d, n ≠ m → (q 0).eval (n : K) ≠ 0) :
    ∃ y : Fin d → ℕ → K, LinearIndependent K y ∧ ∀ i, action q (y i) = 0 := by
  obtain ⟨m,hm⟩ := hd
  exact taylor_solutions_after q d (m+1) hq (fun n hn => hm n (by omega) (by omega))

end
end BinomialPowerSums.SeedDual
