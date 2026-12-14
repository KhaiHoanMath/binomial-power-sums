import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.FieldTheory.Perfect

/-!
# Nilpotent descent for field extensions in characteristic zero

If the two copies of an element in a tensor square differ by a
nilpotent, that element already belongs to the base field. The proof
uses algebraic independence under tensor base change, followed by
separability of the minimal polynomial. It does not require a general
geometric-reducedness theorem for tensor products of fields.
-/

namespace BinomialPowerSums.TensorDescent

open scoped TensorProduct
noncomputable section

variable {K L S σ : Type*} [Field K] [Field L] [Field S]
  [Algebra K L] [Algebra K S]

/-- Algebraic independence survives scalar extension into the tensor
product, where the two field embeddings are kept separate. -/
theorem independent_tensorRight (v : σ → L) (hv : AlgebraicIndependent K v) :
    AlgebraicIndependent S (fun i => (1 : S) ⊗ₜ[K] v i) := by
  let f := MvPolynomial.aeval (R := K) v
  let t : S ⊗[K] MvPolynomial σ K →ₐ[S] S ⊗[K] L :=
    Algebra.TensorProduct.map (AlgHom.id S S) f
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) K S
  have ht : Function.Injective t :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) f.toLinearMap
      hv
  have he : MvPolynomial.aeval (R := S) (fun i => (1 : S) ⊗ₜ[K] v i) =
      t.comp e.symm.toAlgHom := by
    ext i
    simp [t,e,f]
  rw [algebraicIndependent_iff_injective_aeval,he]
  exact ht.comp e.symm.injective

/-- Two roots of a separable polynomial in an algebra over a field
cannot differ by a nonzero nilpotent when one root lies in the field. -/
theorem root_eq_of_nilpotent_sub {T : Type*} [CommRing T] [Algebra S T]
    (p : Polynomial S) (hp : p.Separable) (x : S) (hx : p.IsRoot x)
    (y : T) (hy : Polynomial.aeval y p = 0)
    (hn : IsNilpotent (y-algebraMap S T x)) : y = algebraMap S T x := by
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx
  have hcop := (hq ▸ hp).isCoprime
  have hunit : IsUnit (Polynomial.eval x q) := by
    have hh := hcop.map (Polynomial.evalRingHom x)
    simpa using hh
  have hbase : IsUnit (Polynomial.aeval (algebraMap S T x) q) := by
    rw [Polynomial.aeval_algebraMap_apply]
    exact (show IsUnit (Polynomial.aeval x q) from hunit).map (algebraMap S T)
  have hyunit := Polynomial.isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub hbase hn
  have hmul : (y-algebraMap S T x)*Polynomial.aeval y q = 0 := by
    simpa only [hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] using hy
  exact sub_eq_zero.mp ((hyunit.mul_left_eq_zero).mp hmul)

/-- Nilpotence of the difference of the two tensor copies forces
algebraicity before any separability hypothesis is used. -/
theorem algebraic_of_nilpotent_tensor_difference (x : L)
    (hn : IsNilpotent ((1 : L) ⊗ₜ[K] x-x ⊗ₜ[K] (1 : L))) :
    IsAlgebraic K x := by
  by_contra hx
  have hi : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have ht := independent_tensorRight (S := L) _ hi
  let p : MvPolynomial Unit L := MvPolynomial.X ()-MvPolynomial.C x
  have hp : p ≠ 0 := by
    intro hz
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) hz
    have hs : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 := by
      intro h
      have hh := congrArg (fun f : Unit →₀ ℕ => f ()) h
      simp at hh
    simp [p,hs] at hc
  have he : MvPolynomial.aeval (R := L) (fun _ : Unit => (1 : L) ⊗ₜ[K] x) p =
      (1 : L) ⊗ₜ[K] x-x ⊗ₜ[K] (1 : L) := by
    simp [p]
  obtain ⟨m,hm⟩ := hn
  have hpm : p^m = 0 := ht (by rw [map_pow,he,hm,map_zero])
  exact hp (IsNilpotent.eq_zero ⟨m,hpm⟩)

/-- In characteristic zero, the tensor equalizer is unchanged by
allowing nilpotent differences. -/
theorem mem_base_of_nilpotent_tensor_difference [CharZero K] (x : L)
    (hn : IsNilpotent ((1 : L) ⊗ₜ[K] x-x ⊗ₜ[K] (1 : L))) :
    ∃ a : K, algebraMap K L a = x := by
  have hx := algebraic_of_nilpotent_tensor_difference x hn
  let p := (minpoly K x).map (algebraMap K L)
  have hp : p.Separable := (minpoly.irreducible hx.isIntegral).separable.map
  have hroot : p.IsRoot x := by
    change Polynomial.eval x ((minpoly K x).map (algebraMap K L)) = 0
    rw [Polynomial.eval_map]
    exact minpoly.aeval K x
  have hy : Polynomial.aeval ((1 : L) ⊗ₜ[K] x) p = 0 := by
    change Polynomial.aeval ((1 : L) ⊗ₜ[K] x)
      ((minpoly K x).map (algebraMap K L)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    have hh := congrArg (Algebra.TensorProduct.includeRight : L →ₐ[K] L ⊗[K] L)
      (minpoly.aeval K x)
    simp only [map_zero,← Polynomial.aeval_algHom_apply] at hh
    change Polynomial.aeval ((1 : L) ⊗ₜ[K] x) (minpoly K x) = 0 at hh
    exact hh
  have he := root_eq_of_nilpotent_sub p hp x hroot ((1 : L) ⊗ₜ[K] x) hy hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let t : L ⊗[K] L →ₗ[K] L :=
    (TensorProduct.lid K L).toLinearMap.comp
      (TensorProduct.map f (LinearMap.id : L →ₗ[K] L))
  refine ⟨f x,?_⟩
  change (1 : L) ⊗ₜ[K] x = x ⊗ₜ[K] (1 : L) at he
  have hh := congrArg t he
  change (f 1) • x = (f x) • (1 : L) at hh
  rw [hf,one_smul,Algebra.smul_def,mul_one] at hh
  exact hh.symm

end
end BinomialPowerSums.TensorDescent
