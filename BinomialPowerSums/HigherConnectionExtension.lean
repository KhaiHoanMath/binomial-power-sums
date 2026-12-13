import BinomialPowerSums.FrobeniusSimplicity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Extension of a differential module in a specified basis

The coefficient matrix of a connection extends along a differential
field embedding. Horizontal functionals extend by the same basis, and a
full horizontal system remains full. These constructions are used below
with the actual fifth-power module and the extension ℚ(z) ⊆ ℂ(z).
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection

open scoped Differential
noncomputable section

variable {K F E V ι : Type*} [Field K] [Field F]
  [Differential K] [Differential F] [Algebra K F] [DifferentialAlgebra K F]
  [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

def extensionMatrix (D : Connection K V) (b : Module.Basis ι K V) : ι → ι → K :=
  fun i j => b.repr (D.deriv (b j)) i

/-- The connection after extending its coefficient matrix. -/
def extend (D : Connection K V) (b : Module.Basis ι K V) : Connection F (ι → F) where
  deriv :=
    { toFun := fun x i => (x i)′ + ∑ j, algebraMap K F (extensionMatrix D b i j) * x j
      map_zero' := by ext i; simp
      map_add' := by
        intro x y
        ext i
        simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
        ring }
  leibniz a x := by
    ext i
    change (a*x i)′ + ∑ j, algebraMap K F (extensionMatrix D b i j)*(a*x j) =
      a′*x i + a*((x i)′ + ∑ j, algebraMap K F (extensionMatrix D b i j)*x j)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [show (∑ j, algebraMap K F (extensionMatrix D b i j) * (a * x j)) =
      ∑ j, a * (algebraMap K F (extensionMatrix D b i j) * x j) by
        apply Finset.sum_congr rfl
        intro j _
        ring]
    rw [← Finset.mul_sum]
    ring

/-- The original module maps into its extension through its coordinates. -/
def inclusion (b : Module.Basis ι K V) : V →ₗ[K] (ι → F) where
  toFun v i := algebraMap K F (b.repr v i)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp [Algebra.smul_def]

omit [Differential K] [Differential F] [DifferentialAlgebra K F] [Fintype ι] in
@[simp] theorem inclusion_basis (b : Module.Basis ι K V) (j : ι) :
    inclusion (F := F) b (b j) = Pi.single j 1 := by
  ext i
  simp [inclusion,Module.Basis.repr_self,Finsupp.single_apply,Pi.single_apply,eq_comm]

theorem connection_coordinates (D : Connection K V) (b : Module.Basis ι K V) (v : V) (i : ι) :
    b.repr (D.deriv v) i = (b.repr v i)′ +
      ∑ j, extensionMatrix D b i j * b.repr v j := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum,D.leibniz,map_add,map_smul,Finsupp.coe_finsetSum,Finsupp.coe_add,
    Finsupp.coe_smul,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The original inclusion intertwines the two connections. -/
theorem extend_inclusion (D : Connection K V) (b : Module.Basis ι K V) (v : V) :
    (extend (F := F) D b).deriv (inclusion b v) = inclusion b (D.deriv v) := by
  ext i
  change (algebraMap K F (b.repr v i))′ +
    ∑ j, algebraMap K F (extensionMatrix D b i j) * algebraMap K F (b.repr v j) =
      algebraMap K F (b.repr (D.deriv v) i)
  rw [connection_coordinates,deriv_algebraMap,map_add,map_sum]
  simp only [map_mul]

section Functionals

variable [Field E] [Differential E] [Algebra K E] [Algebra F E]
  [IsScalarTower K F E] [DifferentialAlgebra F E]

/-- Extend a scalar-valued functional by its values on the chosen basis. -/
def extendFunctional (b : Module.Basis ι K V) (f : V →ₗ[K] E) : (ι → F) →ₗ[F] E where
  toFun x := ∑ i, algebraMap F E (x i) * f (b i)
  map_add' x y := by simp [map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← Finset.mul_sum,
      Algebra.smul_def,RingHom.id_apply]

omit [Differential K] [Differential F] [Algebra K F] [DifferentialAlgebra K F]
  [Differential E] [IsScalarTower K F E] [DifferentialAlgebra F E] in
@[simp] theorem extendFunctional_single (b : Module.Basis ι K V) (f : V →ₗ[K] E)
    (i : ι) : extendFunctional (F := F) b f (Pi.single i 1) = f (b i) := by
  simp [extendFunctional,Pi.single_apply]

omit [Differential K] [Differential F] [DifferentialAlgebra K F] [DecidableEq ι]
  [Differential E] [DifferentialAlgebra F E] in
@[simp] theorem extendFunctional_inclusion (b : Module.Basis ι K V) (f : V →ₗ[K] E)
    (v : V) : extendFunctional (F := F) b f (inclusion b v) = f v := by
  change (∑ i, algebraMap F E (algebraMap K F (b.repr v i)) * f (b i)) = f v
  simp only [← IsScalarTower.algebraMap_apply K F E,← Algebra.smul_def]
  simpa only [map_sum,map_smul] using congrArg f (b.sum_repr v)

/-- Restriction of functionals to the original module. -/
def restriction (b : Module.Basis ι K V) :
    ((ι → F) →ₗ[F] E) →ₗ[E] (V →ₗ[K] E) where
  toFun f := (f.restrictScalars K).comp (inclusion b)
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

omit [Differential K] [Differential F] [DifferentialAlgebra K F]
  [Fintype ι] [DecidableEq ι] [Differential E] [DifferentialAlgebra F E] in
@[simp] theorem restriction_apply (b : Module.Basis ι K V)
    (f : (ι → F) →ₗ[F] E) (v : V) : restriction b f v = f (inclusion b v) := rfl

omit [Differential K] [Differential F] [DifferentialAlgebra K F] [DecidableEq ι]
  [Differential E] [DifferentialAlgebra F E] in
@[simp] theorem restriction_extend (b : Module.Basis ι K V) (f : V →ₗ[K] E) :
    restriction b (extendFunctional (F := F) b f) = f := by
  ext v
  exact extendFunctional_inclusion b f v

omit [Differential K] [Differential F] [DifferentialAlgebra K F]
  [Differential E] [DifferentialAlgebra F E] in
theorem restriction_injective (b : Module.Basis ι K V) :
    Function.Injective (restriction (F := F) (E := E) b) := by
  intro f g h
  apply LinearMap.ext
  intro x
  rw [← Finset.univ_sum_single x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := LinearMap.congr_fun h (b i)
  simp only [restriction_apply,inclusion_basis] at hi
  rw [show Pi.single i (x i) = (x i) • Pi.single i (1 : F) by
    rw [← Pi.single_smul']; simp only [smul_eq_mul,mul_one]]
  rw [map_smul,map_smul,hi]

omit [DifferentialAlgebra F E] in
theorem restrict_solution (D : Connection K V) (b : Module.Basis ι K V)
    {f : (ι → F) →ₗ[F] E} (hf : (extend D b).IsSolution f) :
    D.IsSolution (restriction b f) := by
  intro v
  change (f (inclusion b v))′ = f (inclusion b (D.deriv v))
  rw [hf,extend_inclusion]

omit [DifferentialAlgebra K F] [DecidableEq ι] in
theorem extend_solution (D : Connection K V) (b : Module.Basis ι K V)
    {f : V →ₗ[K] E} (hf : D.IsSolution f) :
    (extend (F := F) D b).IsSolution (extendFunctional b f) := by
  intro x
  have hvalues (j : ι) : f (D.deriv (b j)) =
      ∑ i, algebraMap K E (extensionMatrix D b i j) * f (b i) := by
    conv_lhs => rw [← b.sum_repr (D.deriv (b j))]
    simp only [map_sum,map_smul,Algebra.smul_def,extensionMatrix]
  change (∑ i, algebraMap F E (x i) * f (b i))′ =
    ∑ i, algebraMap F E ((x i)′ +
      ∑ j, algebraMap K F (extensionMatrix D b i j)*x j) * f (b i)
  have hder (i : ι) : (algebraMap F E (x i) * f (b i))′ =
      algebraMap F E ((x i)′) * f (b i) + algebraMap F E (x i) *
        ∑ j, algebraMap K E (extensionMatrix D b j i) * f (b j) := by
    rw [Derivation.leibniz,deriv_algebraMap,hf (b i),hvalues]
    simp only [smul_eq_mul]
    ring
  rw [map_sum]
  simp only [hder,map_add,map_sum,map_mul,← IsScalarTower.algebraMap_apply K F E,
    Finset.mul_sum,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Differential K] [Differential F] [DifferentialAlgebra K F] [DecidableEq ι]
  [Differential E] [DifferentialAlgebra F E] in
theorem independent_extended (b : Module.Basis ι K V) {κ : Type*}
    (u : κ → V →ₗ[K] E) (hu : LinearIndependent E u) :
    LinearIndependent E (fun i => extendFunctional (F := F) b (u i)) := by
  apply LinearIndependent.of_comp (restriction b)
  simpa only [Function.comp_def,restriction_extend] using hu

omit [DifferentialAlgebra K F] [DecidableEq ι] in
theorem full_extended [Nonempty ι] (D : Connection K V) (b : Module.Basis ι K V)
    (u : ι → V →ₗ[K] E) (hu : ∀ i, D.IsSolution (u i))
    (hi : LinearIndependent E u) : (extend (F := F) D b).FullSolutions E := by
  have he := independent_extended (F := F) b u hi
  have hspan : Submodule.span E (Set.range fun i => extendFunctional (F := F) b (u i)) = ⊤ := by
    apply he.span_eq_top_of_card_eq_finrank
    rw [Module.finrank_linearMap_self,Module.finrank_pi]
  intro f
  have hle : Submodule.span E (Set.range fun i => extendFunctional (F := F) b (u i)) ≤
      Submodule.span E {f | (extend (F := F) D b).IsSolution f} := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact extend_solution D b (hu i)
  rw [hspan] at hle
  exact hle (Submodule.mem_top)

/-- A common top variation proves simplicity after extension of scalars
provided its extended functional is still injective. That injectivity
is a genuine additional condition and will follow from the actual
complex least differential order in the fifth-power application. -/
theorem simple_extended [Nonempty ι] (D : Connection K V) (b : Module.Basis ι K V)
    (u : ι → V →ₗ[K] E) (hu : ∀ i, D.IsSolution (u i))
    (hi : LinearIndependent E u) (σ : E ≃ₐ[F] E) (seed : V →ₗ[K] E)
    (hinj : Function.Injective (extendFunctional (F := F) b seed))
    (htop : ∀ f : V →ₗ[K] E, D.IsSolution f → f ≠ 0 →
      ∃ (n : ℕ) (c : E), c ≠ 0 ∧
        ∀ x, (variation (σ.restrictScalars K))^[n] (f x) = c*seed x) :
    (extend (F := F) D b).Simple := by
  apply (full_extended D b u hu hi).simple_of_top_variation σ
    (extendFunctional b seed) hinj
  intro f hf hne
  have hresne : restriction b f ≠ 0 := by
    intro hz
    apply hne
    exact restriction_injective b (by simpa using hz)
  obtain ⟨n,c,hc,he⟩ := htop (restriction b f) (restrict_solution D b hf) hresne
  let A : E →ₗ[F] E := σ.toLinearMap - LinearMap.id
  have hA (z : E) : (A^n) z = (variation σ)^[n] z := by
    rw [Module.End.pow_apply]
    rfl
  have hfun : (A^n).comp f = c • extendFunctional b seed := by
    apply restriction_injective b
    ext v
    change (A^n) (f (inclusion b v)) = c * extendFunctional b seed (inclusion b v)
    rw [hA,extendFunctional_inclusion]
    exact he v
  refine ⟨n,c,hc,fun x => ?_⟩
  have hh := LinearMap.congr_fun hfun x
  simpa only [LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,hA] using hh

end Functionals
end
end BinomialPowerSums.PeriodSubquotient.Connection
