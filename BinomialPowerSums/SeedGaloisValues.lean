import BinomialPowerSums.SeedGaloisTwoJets

/-!
# Algebraic independence for values of the horizontal functionals

Every nonzero scalar evaluation of a horizontal solution has an
independent first jet. The argument applies again after differentiating
because horizontality turns the derivative into another evaluation.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

theorem GaloisProperties.chain (hb : GaloisProperties B h χ)
    (hr : 3 ≤ r)
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ →
        (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0) :
    Height B.image (r-2) := by
  obtain ⟨σ,hσ⟩ := hb.local_element
  obtain ⟨hz,hne⟩ := hs _ hσ
  let u := B.closed.linearAction (σ^2)
  have he : (u.toLinearMap - 1 : End ℂ (Fin n → ℂ)) =
      Matrix.toLinAlgEquiv' (B.closed.actionMatrix σ ^ 2 - 1) := by
    rw [map_sub,map_one]
    congr 1
    change Matrix.toLinAlgEquiv' (B.closed.actionMatrix (σ^2)) = _
    rw [pow_two,B.closed.actionMatrix_mul,pow_two]
  refine height_of_chain _ hb.group_irreducible (u := u) ⟨σ^2,rfl⟩ ?_ ?_
  · rw [he,← map_pow,show r-2+1 = r-1 by omega,hz,map_zero]
  · rw [he,← map_pow]
    exact (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr hne

namespace Frame

def value (C : Frame n E) (v : Fin n → K) : (Fin n → ℂ) →ₗ[ℂ] E :=
  Fintype.linearCombination ℂ (fun i => C.u i v)

omit [DifferentialAlgebra K E] in
theorem equivariant (C : Frame n E) (σ : automorphisms E)
    (v : Fin n → K) (x : Fin n → ℂ) :
    C.value v (C.linearAction σ x) = σ.val (C.value v x) := by
  change C.value v ((C.actionMatrix σ).mulVec x) = _
  simp only [value,Fintype.linearCombination_apply,Algebra.smul_def,
    Matrix.mulVec,dotProduct,map_sum,map_mul,automorphism_constant,C.action_formula,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DifferentialAlgebra K E] [IsScalarTower ℂ K E] in
theorem value_deriv (C : Frame n E) (v : Fin n → K) (x : Fin n → ℂ) :
    (C.value v x)′ = C.value (C.D.deriv v) x := by
  have hc (c : ℂ) : (algebraMap ℂ E c)′ = 0 := (C.constants _).mpr ⟨c,rfl⟩
  simp only [value,Fintype.linearCombination_apply,Algebra.smul_def,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz,hc,C.horizontal i,smul_zero,add_zero,smul_eq_mul]

theorem closed_value (C : Frame n E) (v : Fin n → K) (x : Fin n → ℂ) :
    C.field.val (C.closed.value v x) = C.value v x := by
  have he (c : ℂ) : C.field.val (algebraMap ℂ C.Extension c) = algebraMap ℂ E c :=
    (IsScalarTower.algebraMap_apply ℂ K E c).symm
  simp only [value,Fintype.linearCombination_apply,Algebra.smul_def,map_sum,map_mul,he]
  rfl

end Frame

namespace GaloisProperties

variable (hb : GaloisProperties B h χ) {d : ℕ} (hd : Height B.image d) (hpos : 0 < d)

private theorem injective_of_action {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [Differential F] {G : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))}
    (hir : GroupIrreducible G) (f : (Fin n → ℂ) →ₗ[ℂ] F)
    (he : ∀ u ∈ G, ∃ σ : automorphisms F, ∀ x, f (u x) = σ.val (f x))
    {x : Fin n → ℂ} (hx : f x ≠ 0) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Or.resolve_right (hir f.ker ?_)
  · intro ht
    exact hx (by rw [LinearMap.ker_eq_top.mp ht]; rfl)
  intro g hg y hy
  obtain ⟨σ,hσ⟩ := he g hg
  change f y = 0 at hy
  change f (g y) = 0
  rw [hσ,hy,map_zero]

include hb in
theorem evaluation {v : Fin n → K} {x : Fin n → ℂ} (hne : B.value v x ≠ 0) :
    Evaluation B.image (B.closed.value v) := by
  let f := B.closed.value v
  have he : ∀ u ∈ B.image, ∃ σ : automorphisms B.Extension, ∀ x, f (u x) = σ.val (f x) := by
    rintro _ ⟨σ,rfl⟩
    exact ⟨σ,B.closed.equivariant σ v⟩
  refine ⟨injective_of_action hb.group_irreducible f he (x := x) ?_,
    fun a => (B.closed.constants a).mp,he⟩
  intro ht
  apply hne
  rw [← B.closed_value,ht,map_zero]

include hb hd hpos in
theorem independent {v : Fin n → K} {x : Fin n → ℂ} (hne : B.value v x ≠ 0) :
    AlgebraicIndependent K ![B.value v x,(B.value v x)′] := by
  let : CharZero B.Extension :=
    charZero_of_injective_algebraMap (algebraMap ℂ B.Extension).injective
  have hx : x ≠ 0 := fun h => hne (by rw [h,map_zero])
  have hi := ((hb.evaluation hne).independent hd hpos hx).map'
    (f := B.field.val) B.field.val.injective
  convert hi using 1
  funext i
  fin_cases i
  · exact (B.closed_value v x).symm
  · change (B.value v x)′ = B.field.val ((B.closed.value v x)′)
    rw [B.value_deriv,B.closed.value_deriv,B.closed_value]
    rfl

include hb hd hpos in
theorem consecutive (v : Fin n → K) (x : Fin n → ℂ) (hne : B.value v x ≠ 0) (k : ℕ) :
    AlgebraicIndependent K
      ![Differential.deriv^[k] (B.value v x),Differential.deriv^[k+1] (B.value v x)] := by
  induction k generalizing v with
  | zero => exact hb.independent hd hpos hne
  | succ k ih =>
    have hn : (B.value v x)′ ≠ 0 := (hb.independent hd hpos hne).ne_zero 1
    rw [B.value_deriv] at hn
    rw [Function.iterate_succ_apply Differential.deriv k,Function.iterate_succ_apply
      Differential.deriv (k+1),B.value_deriv]
    exact ih _ hn

end GaloisProperties

end
end BinomialPowerSums.SeedGalois
