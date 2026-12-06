import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Smooth.Basic

/-! # Lifting a parameter derivation to a formally smooth algebra

Give the dual numbers A[ε] the K-algebra structure c ↦ c + εc′.
A lift of the identity of A through the square-zero projection is precisely
a derivation on A extending the prescribed parameter derivative.
-/
namespace BinomialPowerSums.SmoothParameterLift
open scoped Differential
noncomputable section
variable (K A : Type*) [Field K] [Differential K] [CommRing A] [Algebra K A]

/-- The base acts on dual numbers through its first-order expansion. -/
def scalarJet : K →+* TrivSqZeroExt A A where
  toFun c := (algebraMap K A c,algebraMap K A c′)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (by
    change algebraMap K A (a+b)′ = algebraMap K A a′ + algebraMap K A b′
    simp)
  map_mul' a b := by
    apply TrivSqZeroExt.ext (map_mul _ _ _)
    change algebraMap K A (a*b)′ =
      algebraMap K A a * algebraMap K A b′ + algebraMap K A a′ * algebraMap K A b
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    rw [mul_comm (algebraMap K A b)]

/-- Every formally smooth chart has a genuine lift of the base derivation;
the smoothness assumption is only used for a square-zero extension. -/
theorem exists_derivation [Algebra.FormallySmooth K A] :
    ∃ P : Derivation ℤ A A, ∀ c : K, P (algebraMap K A c) = algebraMap K A c′ := by
  let S := TrivSqZeroExt A A
  let : Algebra K S := (scalarJet K A).toAlgebra
  let π : S →ₐ[K] A :=
    { (TrivSqZeroExt.fstHom A A A).toRingHom with commutes' := fun _ => rfl }
  have hs : Function.Surjective π := fun a => ⟨TrivSqZeroExt.inl a,rfl⟩
  have hn : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,TrivSqZeroExt.kerIdeal_sq A A⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K A) π hs hn
  have hσ (a : A) : (σ a).fst=a := Algebra.FormallySmooth.liftOfSurjective_apply _ π hs hn a
  let δ := (TrivSqZeroExt.sndHom A A).toAddMonoidHom.comp σ.toRingHom.toAddMonoidHom
  let P : Derivation ℤ A A :=
    { δ.toIntLinearMap with
      map_one_eq_zero' := by change (σ 1).snd=0; rw [map_one,TrivSqZeroExt.snd_one]
      leibniz' := fun a b => by
        change (σ (a*b)).snd = a * (σ b).snd + b * (σ a).snd
        rw [map_mul,TrivSqZeroExt.snd_mul,hσ,hσ]
        change a*(σ b).snd+(σ a).snd*b=_
        rw [mul_comm (σ a).snd b] }
  exact ⟨P,fun c => congrArg TrivSqZeroExt.snd (σ.commutes c)⟩

end
end BinomialPowerSums.SmoothParameterLift
