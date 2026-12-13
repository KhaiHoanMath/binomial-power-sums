import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Transition matrices between fundamental differential systems

Two invertible matrices satisfying the same first-order system have a
horizontal transition matrix. The proof works in a commutative ring,
including the tensor algebras used to compare solution rings.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {R n : Type*} [CommRing R] [Differential R] [Fintype n] [DecidableEq n]

/-- Entrywise differentiation of a matrix. -/
def derivative (Y : Matrix n n R) : Matrix n n R := fun i j => (Y i j)′

omit [Fintype n] [DecidableEq n] in
@[simp] theorem derivative_apply (Y : Matrix n n R) (i j : n) :
    derivative Y i j = (Y i j)′ := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] theorem derivative_zero : derivative (0 : Matrix n n R) = 0 := by
  ext i j
  exact map_zero Differential.deriv

omit [Fintype n] in
@[simp] theorem derivative_one : derivative (1 : Matrix n n R) = 0 := by
  ext i j
  simp only [derivative_apply,Matrix.one_apply,Matrix.zero_apply]
  split_ifs <;> simp

omit [DecidableEq n] in
theorem derivative_mul (Y Z : Matrix n n R) :
    derivative (Y*Z) = derivative Y*Z + Y*derivative Z := by
  ext i j
  simp only [derivative_apply,Matrix.mul_apply,map_sum,Derivation.leibniz,
    smul_eq_mul,Matrix.add_apply,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- The inverse of a horizontal invertible matrix is horizontal. -/
theorem inverse_horizontal (Y : (Matrix n n R)ˣ)
    (hY : derivative (Y : Matrix n n R) = 0) :
    derivative (↑Y⁻¹ : Matrix n n R) = 0 := by
  have h := congrArg derivative Y.mul_inv
  rw [derivative_mul,hY,zero_mul,zero_add,derivative_one] at h
  have hh := congrArg (fun Z : Matrix n n R => (↑Y⁻¹ : Matrix n n R)*Z) h
  simpa only [Units.inv_mul_cancel_left,mul_zero] using hh

/-- Differentiating an inverse fundamental matrix gives the dual system. -/
theorem inverse_system (Y : (Matrix n n R)ˣ) (A : Matrix n n R)
    (hY : derivative (Y : Matrix n n R) = A*(Y : Matrix n n R)) :
    derivative (↑Y⁻¹ : Matrix n n R) = -(↑Y⁻¹ : Matrix n n R)*A := by
  have h := congrArg derivative Y.mul_inv
  rw [derivative_mul,hY,mul_assoc,Units.mul_inv,mul_one,derivative_one] at h
  have hh := congrArg (fun Z : Matrix n n R => (↑Y⁻¹ : Matrix n n R)*Z) h
  rw [mul_add,Units.inv_mul_cancel_left,mul_zero] at hh
  have he : derivative (↑Y⁻¹ : Matrix n n R) = -((↑Y⁻¹ : Matrix n n R)*A) := by
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hh)
  simpa only [neg_mul] using he

/-- The transition between two fundamental matrices of the same
system has constant entries, without any field assumption. -/
theorem transition_horizontal (Y Z : (Matrix n n R)ˣ) (A : Matrix n n R)
    (hY : derivative (Y : Matrix n n R) = A*(Y : Matrix n n R))
    (hZ : derivative (Z : Matrix n n R) = A*(Z : Matrix n n R)) :
    derivative ((↑Y⁻¹ : Matrix n n R)*(Z : Matrix n n R)) = 0 := by
  let T : Matrix n n R := (↑Y⁻¹ : Matrix n n R)*(Z : Matrix n n R)
  have he : (Y : Matrix n n R)*T = (Z : Matrix n n R) :=
    Y.mul_inv_cancel_left _
  have hd := congrArg derivative he
  rw [derivative_mul,hY,hZ,mul_assoc,he] at hd
  have hz : (Y : Matrix n n R)*derivative T = 0 := by
    exact add_left_cancel (hd.trans (add_zero _).symm)
  have hh := congrArg (fun W : Matrix n n R => (↑Y⁻¹ : Matrix n n R)*W) hz
  simpa only [Units.inv_mul_cancel_left,mul_zero] using hh

omit [Fintype n] [DecidableEq n] in
/-- A differential ring homomorphism carries entrywise differentiation
to entrywise differentiation. -/
theorem derivative_map {S : Type*} [CommRing S] [Differential S]
    (f : R →+* S) (hf : ∀ a : R, (f a)′ = f a′) (Y : Matrix n n R) :
    derivative (Y.map f) = (derivative Y).map f := by
  ext i j
  exact hf (Y i j)

/-- The entries of an invertible matrix together with the entries of
its inverse form a finite coordinate family for a solution ring. -/
def coordinates (Y : (Matrix n n R)ˣ) : (n × n) ⊕ (n × n) → R
  | .inl p => (Y : Matrix n n R) p.1 p.2
  | .inr p => (↑Y⁻¹ : Matrix n n R) p.1 p.2

theorem coordinates_horizontal (Y : (Matrix n n R)ˣ)
    (hY : derivative (Y : Matrix n n R) = 0) :
    ∀ i, (coordinates Y i)′ = 0 := by
  intro i
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · exact congrFun (congrFun hY i) j
  · exact congrFun (congrFun (inverse_horizontal Y hY) i) j

omit [Differential R] in
/-- Map an invertible matrix along a ring homomorphism. -/
def mapUnit {S : Type*} [CommRing S] (f : R →+* S)
    (Y : (Matrix n n R)ˣ) : (Matrix n n S)ˣ :=
  Units.map f.mapMatrix.toMonoidHom Y

omit [Differential R] in
@[simp] theorem mapUnit_val {S : Type*} [CommRing S] (f : R →+* S)
    (Y : (Matrix n n R)ˣ) : (mapUnit f Y : Matrix n n S) = (Y : Matrix n n R).map f := rfl

omit [Differential R] in
@[simp] theorem coordinates_mapUnit {S : Type*} [CommRing S] (f : R →+* S)
    (Y : (Matrix n n R)ˣ) (i : (n × n) ⊕ (n × n)) :
    coordinates (mapUnit f Y) i = f (coordinates Y i) := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl

end
end BinomialPowerSums.DifferentialMatrix
