import BinomialPowerSums.ComparisonPositiveLocalization
import BinomialPowerSums.FaceStratumSheaf

/-! # Localization lifts on the actual coordinate faces

The property descends through any surjective algebra map compatible
with parameter differentiation. In particular it holds on every
coordinate face of the torus–cube pair.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open RelativeTopDeRham FaceStratumDeRham

theorem LocalizationLift.of_surjective {B : Type} [CommRing B] [Algebra K B]
    {P : Derivation ℤ A A} {Q : Derivation ℤ B B} (h : LocalizationLift P)
    (φ : A →ₐ[K] B) (hs : Function.Surjective φ) (hd : ∀ x, Q (φ x) = φ (P x)) :
    LocalizationLift Q := by
  let C := Algebra.adjoin K {x : B | Q x = 0}
  have hc {a : A} (ha : a ∈ Algebra.adjoin K {x : A | P x = 0}) : φ a ∈ C := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      apply Algebra.subset_adjoin
      change Q (φ x) = 0
      rw [hd,show P x = 0 from hx,map_zero]
    | algebraMap c => rw [φ.commutes]; exact C.algebraMap_mem c
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact C.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact C.mul_mem h₁ h₂
  intro x
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨b,hb,hu,hy⟩ := h y
  refine ⟨φ b,hc hb,hu.map φ,?_⟩
  rw [← map_mul]
  exact hc hy

theorem face_localization {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) :
    LocalizationLift (faceDerivative B E) :=
  (parameter_localization (polarPolynomial B)).of_surjective
    (Ideal.Quotient.mkₐ K (faceIdeal B E)) Ideal.Quotient.mk_surjective (faceDerivative_mk B E)

end
end BinomialPowerSums.AffineComparison
