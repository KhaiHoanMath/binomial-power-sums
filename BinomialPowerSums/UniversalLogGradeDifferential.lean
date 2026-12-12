import BinomialPowerSums.LogBoundaryGraded
import BinomialPowerSums.UniversalLogWeightDifferential
import BinomialPowerSums.UniversalExteriorComparison

/-! # Universal differential on the positive weight quotients

The differential on each quotient is defined before choosing a local
coframe, by descent of the de Rham differential on the complement. -/
namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
universe u
variable {K A S J : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]

private def project {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P Q : Submodule F V) : P →ₗ[F] gradedQuotient P Q := (Q.comap P.subtype).mkQ

private def descend {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (P Q : Submodule F V) (P' Q' : Submodule F W)
    (f : P →ₗ[F] P') (h : ∀ x : P, x.1 ∈ Q → (f x).1 ∈ Q') :
    gradedQuotient P Q →ₗ[F] gradedQuotient P' Q' :=
  (Q.comap P.subtype).mapQ (Q'.comap P'.subtype) f h

/-- The quotient map from the upper term of the pole filtration. -/
def gradeProjection (v : J → Sˣ) (n w : ℕ) : weightSpace (K:=K) (A:=A) v n (w+1) →ₗ[K]
    weightGraded (K:=K) (A:=A) v n w := project _ _

/-- Restrict the universal differential to the pole filtration. -/
def universalWeightD (v : J → Sˣ) (n w : ℕ) : weightSpace (K:=K) (A:=A) v n w →ₗ[K]
    weightSpace (K:=K) (A:=A) v (n+1) w :=
  ((deRhamDifferential (A:=K) (B:=S) n).comp (weightSpace (A:=A) v n w).subtype).codRestrict _
    (fun x => universalD_weight (K:=K) (A:=A) v n w x.2)

/-- The differential induced by the universal exterior differential of S/K. -/
def universalGradeD (v : J → Sˣ) (n w : ℕ) : weightGraded (K:=K) (A:=A) v n w →ₗ[K]
    weightGraded (K:=K) (A:=A) v (n+1) w :=
  descend _ _ _ _
    (universalWeightD (K:=K) (A:=A) v n (w+1)) (fun _ hx => universalD_weight (K:=K) (A:=A) v n w hx)

theorem universalGradeD_projection (v : J → Sˣ) (n w : ℕ)
    (x : weightSpace (K:=K) (A:=A) v n (w+1)) :
    universalGradeD (K:=K) (A:=A) v n w (gradeProjection (K:=K) (A:=A) v n w x) =
      gradeProjection (K:=K) (A:=A) v (n+1) w (universalWeightD (K:=K) (A:=A) v n (w+1) x) := rfl

theorem universalGradeD_sq (v : J → Sˣ) (n w : ℕ)
    (x : weightGraded (K:=K) (A:=A) v n w) :
    universalGradeD (K:=K) (A:=A) v (n+1) w (universalGradeD (K:=K) (A:=A) v n w x) = 0 := by
  obtain ⟨x⟩ := x
  change gradeProjection (K:=K) (A:=A) v (n+1+1) w _ = 0
  rw [← (gradeProjection (K:=K) (A:=A) v (n+1+1) w).map_zero]
  exact congrArg (gradeProjection (K:=K) (A:=A) v (n+1+1) w)
    (Subtype.ext (deRhamDifferential_comp_self n x.1))

theorem universalGradeD_eq_weightGradedD {d : ℕ} (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (v : J → Sˣ) (n w : ℕ) :
    universalGradeD (K:=K) (A:=A) v n w = weightGradedD b hb v n w := by
  apply LinearMap.ext
  intro x
  obtain ⟨x⟩ := x
  exact congrArg (gradeProjection (K:=K) (A:=A) v (n+1) w)
    (Subtype.ext (LinearMap.congr_fun (UniversalExterior.frameExteriorD_eq_universal b hb n).symm x.1))

end
end BinomialPowerSums.LogBoundary
