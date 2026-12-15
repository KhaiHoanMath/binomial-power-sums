import BinomialPowerSums.OrthogonalExceptional

/-!
# From lines of reflection normals to all reflections

A sum of available directions can pass through the null cone. Vary the
coefficient of the first direction, avoid the finitely many intersections,
then specialize back to the desired coefficient.
-/

namespace BinomialPowerSums.OrthogonalClosure

open Module Polynomial UnipotentOrbit
noncomputable section
set_option maxHeartbeats 550000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (G : Subgroup (V ≃ₗ[ℂ] V))

private theorem avoid_null (v w : V) (hv : B v v ≠ 0) :
    {t : ℂ | B (v+t • w) (v+t • w) ≠ 0}.Infinite := by
  let p : ℂ[X] := C (B v v) + X * C (B v w) +
    X * (C (B w v) + X * C (B w w))
  have he (t : ℂ) : p.eval t = B (v+t • w) (v+t • w) := by
    simp only [p,eval_add,eval_mul,eval_C,eval_X,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hp : p ≠ 0 := fun hz => hv (by simpa [hz] using (he 0).symm)
  apply ((Set.infinite_univ : (Set.univ : Set ℂ).Infinite).sdiff
    (finite_setOfPred_isRoot hp)).mono
  intro t ht
  exact fun h => ht.2 ((he t).trans h)

private theorem translates (hc : ClosedAxes B G) {x y : V}
    (hx : ∀ v, Axis B G v → B v v ≠ 0 → Line B G v x)
    (hy : ∀ v, Axis B G v → B v v ≠ 0 → Line B G v y)
    (v : V) (hv : Axis B G v) (hn : B v v ≠ 0) :
    Line B G v (x+y) := by
  intro a
  rw [smul_add,← add_assoc,add_right_comm]
  refine full_line B G hc (v + a • y) x ?_ a
  apply (avoid_null B v x hn).mono
  intro t ht
  change Axis B G (v + a • y + t • x)
  rw [add_right_comm]
  exact hy _ (hx v hv hn t) ht a

theorem all_axes (hs : B.IsSymm) (hp : Preserved B G) (hc : ClosedAxes B G)
    (hir : UnipotentOrbit.Irreducible G)
    {v : V} (hv : Axis B G v) (hn : B v v ≠ 0) (w : V) : Axis B G w := by
  let A := {z : V | Axis B G z ∧ B z z ≠ 0}
  have hspan : Submodule.span ℂ A = ⊤ := by
    have hst : ∀ g ∈ G, ∀ y ∈ A, g y ∈ A := fun g hg y hy =>
      ⟨conjugate B G hp hy.1 _ hg,(hp g hg y y).trans_ne hy.2⟩
    have he : away A [] = A := by ext; simp [away]
    rw [← he]
    exact spans G hir A hst ⟨v,⟨hv,hn⟩,fun h => hn (by rw [h,map_zero])⟩ [] (by simp)
  have ht (x : V) (hx : x ∈ Submodule.span ℂ A) :
      ∀ z, Axis B G z → B z z ≠ 0 → Line B G z x := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun _ h h' => any_line B G hs hp hc hir h hx.1 h' hx.2
    | zero => exact fun _ h _ t => by simpa using h
    | add x y _ _ hx hy => exact translates B G hc hx hy
    | smul a y _ hy =>
      intro z hz hn t
      rw [smul_smul]
      exact hy z hz hn _
  simpa using ht (w-v) (by rw [hspan]; trivial) v hv hn 1

end
end BinomialPowerSums.OrthogonalClosure
