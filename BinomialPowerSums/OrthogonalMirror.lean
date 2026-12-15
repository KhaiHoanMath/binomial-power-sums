import BinomialPowerSums.SeedGaloisAvoidance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal reflections and polynomial specialization

The reflection map is defined as the identity on the null cone.
This convention makes the condition that the reflection belongs to
a subgroup meaningful everywhere.
-/

namespace BinomialPowerSums.OrthogonalClosure

open Module Polynomial UnipotentOrbit
noncomputable section
set_option maxHeartbeats 550000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (G : Subgroup (V ≃ₗ[ℂ] V))

def op (v : V) : End ℂ V :=
  1 - ((2:ℂ) / B v v) • (B v).smulRight v

theorem op_apply (v x : V) : op B v x = x - (2 * B v x / B v v) • v := by
  simp only [op,LinearMap.sub_apply,End.one_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,smul_smul,div_mul_eq_mul_div]

theorem op_op (v x : V) : op B v (op B v x) = x := by
  rw [op_apply,op_apply,map_sub,map_smul,smul_eq_mul]
  by_cases hv : B v v = 0
  · simp [hv]
  rw [div_mul_cancel₀ _ hv,show B v x - 2 * B v x = -(B v x) by ring,
    mul_neg,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]

def mirror (v : V) : V ≃ₗ[ℂ] V :=
  { op B v with
    invFun := op B v
    left_inv := op_op B v
    right_inv := op_op B v }

theorem mirror_apply (v x : V) :
    mirror B v x = x - (2 * B v x / B v v) • v := op_apply _ _ _

theorem involution (v x : V) : mirror B v (mirror B v x) = x := op_op _ _ _

theorem isometry (hs : B.IsSymm) (v x y : V) :
    B (mirror B v x) (mirror B v y) = B x y := by
  simp only [mirror_apply,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hs.eq x v]
  by_cases hv : B v v = 0
  · simp [hv]
  field_simp
  ring

def Axis (v : V) : Prop := mirror B v ∈ G

theorem null {v : V} (hv : B v v = 0) : Axis B G v := by
  have he : mirror B v = 1 := by
    apply LinearEquiv.ext
    intro w
    rw [mirror_apply,hv,div_zero,zero_smul,sub_zero]
    rfl
  unfold Axis
  rw [he]
  exact G.one_mem

theorem scale {v : V} (hv : Axis B G v) (c : ℂ) : Axis B G (c • v) := by
  by_cases hc : c = 0
  · exact null B G (by simp [hc])
  by_cases h : B v v = 0
  · exact null B G (by simp [h])
  have he : mirror B (c • v) = mirror B v := by
    apply LinearEquiv.ext
    intro w
    simp only [mirror_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]
    congr 2
    field_simp
  unfold Axis
  rw [he]
  exact hv

def Preserved : Prop := ∀ g ∈ G, ∀ x y, B (g x) (g y) = B x y

theorem conjugate (hp : Preserved B G) {v : V} (hv : Axis B G v)
    (g : V ≃ₗ[ℂ] V) (hg : g ∈ G) : Axis B G (g v) := by
  have he : mirror B (g v) = g * mirror B v * g⁻¹ := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    change _ = g (mirror B v (g.symm (g y)))
    rw [g.symm_apply_apply,mirror_apply,mirror_apply,hp _ hg,hp _ hg,map_sub,map_smul]
  unfold Axis
  rw [he]
  exact G.mul_mem (G.mul_mem hg hv) (G.inv_mem hg)

/-- A polynomial curve carries the axis property from an infinite
set of parameters to every specialization. -/
def ClosedAxes : Prop :=
  ∀ (ι : Type) (e : ι → ℂ), Function.Injective e → ∀ w : ι → V,
    (∀ f : V →ₗ[ℂ] ℂ, ∃ p : ℂ[X], ∀ i, p.eval (e i) = f (w i)) →
    {i | Axis B G (w i)}.Infinite → ∀ i, Axis B G (w i)

def Line (x y : V) : Prop := ∀ t : ℂ, Axis B G (x + t • y)

theorem full_line (hc : ClosedAxes B G) (x y : V)
    (h : {t : ℂ | Axis B G (x + t • y)}.Infinite) : Line B G x y :=
  hc ℂ id Function.injective_id _ (fun f => ⟨C (f x) + X * C (f y),
    fun t => by simp; ring⟩) h

end
end BinomialPowerSums.OrthogonalClosure
