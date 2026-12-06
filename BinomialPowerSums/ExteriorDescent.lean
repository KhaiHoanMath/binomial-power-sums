import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # Wedging with a fixed one-form after quotienting by that one-form

If a surjection p : M → L has kernel Rθ, then
θ ∧ w₁ ∧ ⋯ ∧ w_q depends only on the images of the wᵢ in L. This
gives a canonical map Λ^q L → Λ^{q+1} M without choosing a linear
splitting, even when p admits none. -/

namespace BinomialPowerSums.ExteriorDescent
noncomputable section
open scoped ExteriorAlgebra
variable {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] {q : ℕ}

private theorem wedge_add_fixed (θ : M) (v : Fin q → M) (a : Fin q → R) :
    exteriorPower.ιMulti R (q+1) (Fin.cons θ (fun i => v i + a i • θ)) =
      exteriorPower.ιMulti R (q+1) (Fin.cons θ v) := by
  classical
  let w (s : Finset (Fin q)) : Fin (q+1) → M := Fin.cons θ (fun i => if i ∈ s then v i + a i • θ else v i)
  let F := exteriorPower.ιMulti R (q+1) (M := M)
  have hs (s : Finset (Fin q)) : F (w s) = F (Fin.cons θ v) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hval : w s i.succ = v i := by simp [w, hi]
      have upd : w (insert i s) = Function.update (w s) i.succ (v i + a i • θ) := by
        funext j
        induction j using Fin.cases with
        | zero => rw [Function.update_of_ne i.succ_ne_zero.symm]; rfl
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w]
          · simp [w, h, Function.update_of_ne]
      have hz : F (Function.update (w s) i.succ θ) = 0 := by
        refine F.map_eq_zero_of_eq _ (i := 0) (j := i.succ) ?_ i.succ_ne_zero.symm
        rw [Function.update_of_ne i.succ_ne_zero.symm, Function.update_self]
        rfl
      rw [upd, F.map_update_add, F.map_update_smul, hz, smul_zero, add_zero,
        ← hval, Function.update_eq_self, ih]
  simpa only [w, Finset.mem_univ, if_true] using hs Finset.univ

variable (p : M →ₗ[R] L) (hp : Function.Surjective p) (θ : M)
variable (hker : ∀ x : M, p x = 0 → ∃ a : R, x = a • θ)
include hker in
private theorem wedge_lifts_eq (v w : Fin q → M) (h : ∀ i, p (v i) = p (w i)) :
    ((exteriorPower.ιMulti R (q+1)).curryLeft θ) v =
      ((exteriorPower.ιMulti R (q+1)).curryLeft θ) w := by
  choose a ha using fun i => hker (v i - w i) (by rw [map_sub, h i, sub_self])
  have hv : v = fun i => w i + a i • θ := by
    funext i
    rw [← ha i]
    abel
  rw [hv]
  exact wedge_add_fixed θ w a

private def sectionOf := Function.surjInv hp

private theorem projection_section (z : L) : p (sectionOf p hp z) = z :=
  Function.rightInverse_surjInv hp z

/-- Alternating evaluation after lifting once in each slot. -/
private def liftedWedge (q : ℕ) : L [⋀^Fin q]→ₗ[R] (⋀[R]^(q+1) M) := by
  classical
  let G := (exteriorPower.ιMulti R (q+1)).curryLeft θ
  let s := sectionOf p hp
  have hs (z : L) : p (s z) = z := projection_section p hp z
  refine
    { toFun := fun v => G (s ∘ v)
      map_update_add' := ?_
      map_update_smul' := ?_
      map_eq_zero_of_eq' := ?_ }
  · intro _ v i x y
    simp only [Function.comp_update]
    refine (wedge_lifts_eq p θ hker _ (Function.update (s ∘ v) i (s x + s y)) ?_).trans (G.map_update_add _ _ _ _)
    intro j
    by_cases h : j = i
    · subst j; simp [hs]
    · simp [Function.update_of_ne h]
  · intro _ v i c x
    simp only [Function.comp_update]
    refine (wedge_lifts_eq p θ hker _ (Function.update (s ∘ v) i (c • s x)) ?_).trans (G.map_update_smul _ _ _ _)
    intro j
    by_cases h : j = i
    · subst j; simp [hs]
    · simp [Function.update_of_ne h]
  · intro v i j hv hij
    refine G.map_eq_zero_of_eq _ (i := i) (j := j) ?_ hij
    exact congrArg s hv

/-- Left exterior multiplication by θ descended to the quotient by Rθ. -/
def wedgeQuotient (q : ℕ) : (⋀[R]^q L) →ₗ[R] (⋀[R]^(q+1) M) :=
  exteriorPower.alternatingMapLinearEquiv (liftedWedge p hp θ hker q)

/-- On arbitrary representatives the descended map is ordinary wedging by θ. -/
theorem wedgeQuotient_generator (v : Fin q → M) :
    wedgeQuotient p hp θ hker q (exteriorPower.ιMulti R q (p ∘ v)) =
      exteriorPower.ιMulti R (q+1) (Fin.cons θ v) := by
  rw [wedgeQuotient, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  apply wedge_lifts_eq p θ hker
  intro i
  exact projection_section p hp (p (v i))

end
end BinomialPowerSums.ExteriorDescent
