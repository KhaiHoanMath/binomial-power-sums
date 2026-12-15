import BinomialPowerSums.JetOrbitWronskian

/-!
# Recovering the preserved form from the first n derivatives

The Wronskian identifies the n coordinate functions with a basis
after extension of scalars. Expanding successively in each variable
gives unique coefficients for the invariant bilinear form.
-/

namespace BinomialPowerSums.JetOrbit

open Module
noncomputable section
set_option maxHeartbeats 600000

variable {E : Type} [Field E] [Algebra ℂ E] {n : ℕ}
variable (f : Fin n → (Fin n → ℂ) →ₗ[ℂ] E)

def Separates : Prop :=
  ∀ a : Fin n → E, (∀ v, (∑ i, a i * f i v) = 0) → ∀ i, a i = 0

theorem unique (hs : Separates f) (a b : Fin n → E)
    (he : ∀ v, (∑ i, a i * f i v) = ∑ i, b i * f i v) : a = b := by
  apply sub_eq_zero.mp
  funext i
  apply hs
  intro v
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,he v,sub_self]

theorem coordinates (hs : Separates f) (g : (Fin n → ℂ) →ₗ[ℂ] E) :
    ∃ a : Fin n → E, ∀ x, (∑ i, a i * f i x) = g x := by
  let b := Pi.basisFun ℂ (Fin n)
  let T : Module.End E (Fin n → E) :=
    { toFun := fun a j => ∑ i, a i * f i (b j)
      map_add' := by intro a c; ext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a c; ext j; simp [mul_assoc,Finset.mul_sum] }
  have hinj : Function.Injective T := by
    intro a c h
    have he : combination f a = combination f c := by
      apply b.ext
      intro i
      rw [combination_apply,combination_apply]
      exact congrFun h i
    apply unique f hs
    intro v
    rw [← combination_apply,← combination_apply,he]
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hinj (fun i => g (b i))
  have hg : combination f a = g := by
    apply b.ext
    intro i
    rw [combination_apply]
    exact congrFun ha i
  exact ⟨a,fun x => by rw [← combination_apply,hg]⟩

theorem bilinear (hs : Separates f) (F : LinearMap.BilinForm ℂ (Fin n → ℂ)) :
    ∃ a : Fin n → Fin n → E, ∀ x y,
      (∑ i, (∑ j, a i j * f j y) * f i x) = algebraMap ℂ E (F y x) := by
  let g := (Algebra.linearMap ℂ E)
  choose u hu using fun y => coordinates f hs (g.comp (F y))
  have hadd (v w : Fin n → ℂ) : u (v+w) = u v + u w := by
    apply unique f hs
    intro x
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hu,LinearMap.comp_apply,
      map_add,LinearMap.add_apply]
  have hsmul (c : ℂ) (v : Fin n → ℂ) : u (c • v) = c • u v := by
    apply unique f hs
    intro x
    simp only [Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum,hu,LinearMap.comp_apply,
      map_smul,LinearMap.smul_apply]
  let b : (Fin n → ℂ) →ₗ[ℂ] Fin n → E :=
    { toFun := u, map_add' := hadd, map_smul' := hsmul }
  choose a ha using fun i => coordinates f hs ((LinearMap.proj i).comp b)
  refine ⟨a,fun x y => ?_⟩
  simp_rw [ha]
  exact hu y x

theorem bilinear_unique (hs : Separates f) (a b : Fin n → Fin n → E)
    (he : ∀ x y, (∑ i, (∑ j, a i j * f j y) * f i x) =
      ∑ i, (∑ j, b i j * f j y) * f i x) : a = b := by
  funext i
  apply unique f hs
  intro y
  exact congrFun (unique f hs (fun i => ∑ j, a i j * f j y)
    (fun i => ∑ j, b i j * f j y) (fun x => he x y)) i

end
end BinomialPowerSums.JetOrbit
