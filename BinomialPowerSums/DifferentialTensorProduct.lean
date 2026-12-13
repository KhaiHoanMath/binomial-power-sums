import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The derivation on a tensor product of differential algebras

The derivation sends `a ⊗ b` to `a′ ⊗ b + a ⊗ b′`. Its well-definedness
uses compatibility of both derivations with the common base. Neither
algebra has to be a field or a domain.
-/

namespace BinomialPowerSums.DifferentialTensorProduct

open scoped Differential TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Differential K] [Differential A] [Differential B]
  [DifferentialAlgebra K A] [DifferentialAlgebra K B]

private def raw : A →+ B →+ A ⊗[K] B where
  toFun a :=
    { toFun := fun b => a′ ⊗ₜ[K] b + a ⊗ₜ[K] b′
      map_zero' := by simp
      map_add' := fun b c => by
        simp only [map_add,TensorProduct.tmul_add]
        abel }
  map_zero' := by ext b; simp
  map_add' a c := by
    ext b
    change (a+c)′ ⊗ₜ[K] b + (a+c) ⊗ₜ[K] b′ =
      (a′ ⊗ₜ[K] b + a ⊗ₜ[K] b′) + (c′ ⊗ₜ[K] b + c ⊗ₜ[K] b′)
    simp only [map_add,TensorProduct.add_tmul]
    abel

private theorem derivative_smul {S : Type*} [CommRing S] [Algebra K S]
    [Differential S] [DifferentialAlgebra K S] (r : K) (a : S) :
    (r • a)′ = r • a′ + r′ • a := by
  simp only [Algebra.smul_def,Derivation.leibniz,deriv_algebraMap,
    Algebra.algebraMap_self,RingHom.id_apply]
  rw [mul_comm a]

private theorem raw_balanced (r : K) (a : A) (b : B) :
    raw (K := K) (r • a) b = raw (K := K) a (r • b) := by
  change (r • a)′ ⊗ₜ[K] b + (r • a) ⊗ₜ[K] b′ =
    a′ ⊗ₜ[K] (r • b) + a ⊗ₜ[K] (r • b)′
  rw [derivative_smul,derivative_smul]
  simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,
    TensorProduct.smul_tmul]
  abel

/-- The additive operator underlying tensor-product differentiation. -/
def derivativeAdd : A ⊗[K] B →+ A ⊗[K] B :=
  TensorProduct.liftAddHom raw raw_balanced

@[simp] theorem derivativeAdd_tmul (a : A) (b : B) :
    derivativeAdd (a ⊗ₜ[K] b) = a′ ⊗ₜ[K] b + a ⊗ₜ[K] b′ := rfl

theorem derivativeAdd_mul (x y : A ⊗[K] B) :
    derivativeAdd (x*y) = x*derivativeAdd y + y*derivativeAdd x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,derivativeAdd_tmul,
        Derivation.leibniz,smul_eq_mul,TensorProduct.add_tmul,TensorProduct.tmul_add,
        mul_add,Algebra.TensorProduct.tmul_mul_tmul]
      simp only [mul_comm,add_left_comm,add_assoc]
    | add y z hy hz =>
      simp only [mul_add,map_add,hy,hz,add_mul]
      abel
  | add x z hx hz =>
    simp only [add_mul,map_add,hx,hz,mul_add]
    abel

/-- The canonical derivation on the tensor product. -/
def derivative : Derivation ℤ (A ⊗[K] B) (A ⊗[K] B) :=
  Derivation.mk' derivativeAdd.toIntLinearMap derivativeAdd_mul

@[instance_reducible] def differential : Differential (A ⊗[K] B) := ⟨derivative⟩

attribute [local instance] differential

@[simp] theorem derivative_tmul (a : A) (b : B) :
    (a ⊗ₜ[K] b)′ = a′ ⊗ₜ[K] b + a ⊗ₜ[K] b′ := rfl

/-- The left inclusion into the tensor product is differential. -/
theorem left_differentialAlgebra : DifferentialAlgebra A (A ⊗[K] B) := by
  constructor
  intro a
  simp only [Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self,
    RingHom.id_apply,derivative_tmul,Derivation.map_one_eq_zero,
    TensorProduct.tmul_zero,add_zero]

/-- The right inclusion also commutes with differentiation. -/
theorem derivative_includeRight (b : B) :
    ((Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B) b)′ =
      (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B) b′ := by
  simp only [Algebra.TensorProduct.includeRight_apply,derivative_tmul,
    Derivation.map_one_eq_zero,TensorProduct.zero_tmul,zero_add]

end
end BinomialPowerSums.DifferentialTensorProduct
