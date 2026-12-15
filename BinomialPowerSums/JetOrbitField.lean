import BinomialPowerSums.SeedClassical
import BinomialPowerSums.JetOrbitWronskian

/-!
# Successive homogeneous columns in an actual solution field

The coefficient field for each step contains all evaluations on
earlier columns, including their entire derivative sequences.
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

open OrthogonalClosure OrthogonalClosure.Specialization

open JetOrbit
set_option backward.isDefEq.respectTransparency.types false

namespace Frame

variable (C : Frame n E)

omit [DifferentialAlgebra K E] [IsScalarTower ℂ K E] in
theorem value_iterate (v : Fin n → K) (x : Fin n → ℂ) (i : ℕ) :
    C.value (C.D.deriv^[i] v) x = Differential.deriv^[i] (C.value v x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,C.value_deriv]

def earlier (W : Submodule ℂ (Fin n → ℂ)) : IntermediateField K C.Extension :=
  IntermediateField.adjoin K {z | ∃ v, ∃ x ∈ W, C.closed.value v x = z}

theorem earlier_derivatives (W : Submodule ℂ (Fin n → ℂ)) (v : Fin n → K)
    {x : Fin n → ℂ} (hx : x ∈ W) (i : ℕ) :
    Differential.deriv^[i] (C.closed.value v x) ∈ C.earlier W :=
  IntermediateField.subset_adjoin _ _ ⟨_,x,hx,C.closed.value_iterate v x i⟩

def observations (d : ℕ) (v : Fin n → K) (i : Fin d) :=
  C.closed.value (C.closed.D.deriv^[i.val] v)

theorem lift_all {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
    (hg : FullIsometryGroup C.image F) (v : Fin n → K) (d : ℕ) (x : Fin n → ℂ) :
    Lifts F ⊥ (C.observations d v) K x := by
  intro g hi _
  obtain ⟨σ,rfl⟩ := (hg _).mpr hi
  exact ⟨σ.val,fun i => (C.closed.equivariant σ _ x).symm⟩

theorem lift_stabilizer {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
    (hg : FullIsometryGroup C.image F) (W : Submodule ℂ (Fin n → ℂ))
    (v : Fin n → K) (d : ℕ) (x : Fin n → ℂ) :
    Lifts F W (C.observations d v) (C.earlier W) x := by
  intro g hi hfix
  obtain ⟨σ,rfl⟩ := (hg _).mpr hi
  have hs (a : C.Extension) (ha : a ∈ C.earlier W) : σ.val a = a := by
    unfold earlier at ha
    induction ha using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨u,y,hy,rfl⟩ := hz
      rw [← C.closed.equivariant σ,hfix y hy]
    | algebraMap c => rw [σ.val.commutes]
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
    | inv x _ hx => rw [map_inv₀,hx]
  let τ : C.Extension ≃ₐ[C.earlier W] C.Extension :=
    { σ.val.toRingEquiv with commutes' := fun a => hs a.val a.property }
  exact ⟨τ,fun i => (C.closed.equivariant σ _ x).symm⟩

end Frame

end
end BinomialPowerSums.SeedGalois
