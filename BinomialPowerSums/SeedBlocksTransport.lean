import BinomialPowerSums.SeedBlocksFinite

/-!
# Restriction after extending the field of coefficients

Embed a generated solution field into a larger differential field with
the same constants. Every automorphism of the latter fixing the rational
parameter induces the same action on the original solution coordinates.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open PeriodSubquotient
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra ℂ E] [Algebra ℂ F] [Differential E] [Differential F]
  [IsScalarTower ℂ K E] [IsScalarTower ℂ K F]
  (B : Frame n E) (φ : E →ₐ[K] F) (hφ : ∀ x, φ x′ = (φ x)′)
  (hc : ∀ x : F, x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ F c)

theorem transported (hφ : ∀ x, φ x′ = (φ x)′)
    (hc : ∀ x : F, x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ F c) :
    ∃ C : Frame n F, C.D = B.D ∧ ∀ i v, C.u i v = φ (B.u i v) := by
  have hφi : Function.Injective φ := φ.injective
  let y (i : Fin n) := φ.toLinearMap.comp (B.u i)
  have hy (i) : B.D.IsSolution (y i) := by
    intro v
    change (φ (B.u i v))′ = φ (B.u i _)
    rw [← hφ,B.horizontal]
  refine ⟨⟨B.D,y,hy,?_,hc⟩,rfl,fun _ _ => rfl⟩
  apply Connection.independent_over_solution_field B.D (C := ℂ)
    (fun a ha => (hc a).mp ha) _ hy
  rw [Fintype.linearIndependent_iff]
  intro c h i
  apply (algebraMap ℂ E).injective
  rw [map_zero]
  apply Fintype.linearIndependent_iff.mp B.independent (fun j => algebraMap ℂ E (c j))
  apply LinearMap.ext
  intro v
  apply hφi
  have hv := congrFun h v
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at hv
  simp only [Algebra.smul_def] at hv
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,map_sum,
    map_mul,map_zero,IsScalarTower.algebraMap_apply ℂ K E,φ.commutes,
    ← IsScalarTower.algebraMap_apply ℂ K F]
  exact hv

omit [IsScalarTower ℂ K E] in
private theorem preserved (hgen : B.field = ⊤) (C : Frame n F)
    (he : ∀ i v, C.u i v = φ (B.u i v)) (τ : automorphisms F) (x : E) :
    τ.val (φ x) ∈ φ.fieldRange := by
  have hx : x ∈ B.field := by rw [hgen]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,v⟩,rfl⟩ := hx
    rw [← he,C.action_formula]
    apply IntermediateField.sum_mem
    intro j _
    rw [IsScalarTower.algebraMap_apply ℂ K F]
    exact φ.fieldRange.mul_mem (φ.fieldRange.algebraMap_mem _) ⟨_,(he j v).symm⟩
  | algebraMap a =>
    rw [φ.commutes,τ.val.commutes]
    exact φ.fieldRange.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add,map_add]; exact φ.fieldRange.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul,map_mul]; exact φ.fieldRange.mul_mem hx hy
  | inv x _ hx => rw [map_inv₀,map_inv₀]; exact φ.fieldRange.inv_mem hx

theorem restrict_transport (hgen : B.field = ⊤) (hφ : ∀ x, φ x′ = (φ x)′)
    (C : Frame n F) (he : ∀ i v, C.u i v = φ (B.u i v)) (τ : automorphisms F) :
    ∃ σ : automorphisms E, (∀ x, φ (σ.val x) = τ.val (φ x)) ∧
      B.actionMatrix σ = C.actionMatrix τ := by
  have hφi : Function.Injective φ := φ.injective
  have ha (τ : automorphisms F) (x : E) : ∃ y, φ y = τ.val (φ x) :=
    B.preserved φ hgen C he τ x
  choose u hu using ha
  let e : E ≃ₐ[K] E := {
    toFun := u τ
    invFun := u τ⁻¹
    left_inv := fun x => hφi (by
      rw [hu,hu]; exact τ.val.symm_apply_apply _)
    right_inv := fun x => hφi (by
      rw [hu,hu]; exact τ.val.apply_symm_apply _)
    map_add' := fun x y => hφi (by simp only [hu,map_add])
    map_mul' := fun x y => hφi (by simp only [hu,map_mul])
    commutes' := fun a => hφi (by rw [hu,φ.commutes,τ.val.commutes]) }
  have hd : e ∈ automorphisms E := by
    intro x
    apply hφi
    change φ (u τ x)′ = φ (u τ x′)
    rw [hφ,hu,τ.prop,hu,hφ]
  let σ : automorphisms E := ⟨e,hd⟩
  have hm (x) : φ (σ.val x) = τ.val (φ x) := hu τ x
  refine ⟨σ,hm,?_⟩
  ext i j
  refine congrFun (B.actionMatrix_unique σ j (fun a => C.actionMatrix τ a j) ?_) i
  intro v
  apply hφi
  rw [hm,← he,C.action_formula]
  simp only [map_sum,map_mul,IsScalarTower.algebraMap_apply ℂ K E,φ.commutes,
    ← IsScalarTower.algebraMap_apply ℂ K F,he]

end
end BinomialPowerSums.SeedGalois.Frame
