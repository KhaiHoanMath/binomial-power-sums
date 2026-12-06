import BinomialPowerSums.CrossingExteriorGrade
import BinomialPowerSums.LogBoundaryGraded

/-! # The genuine differential on the ambient-linear pole-weight quotient -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}

/-- The already-constructed graded differential, expressed using the
same quotient regarded as an ambient-ring module. -/
def exteriorGradeD (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j,Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : J→Sˣ) (n w : ℕ) (x : ExteriorGrade (K:=K) A u n w) : ExteriorGrade (K:=K) A u (n+1) w :=
  weightGradedD (K:=K) (A:=A) b hb u n w x

theorem exteriorGradeD_mk (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j,Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : J→Sˣ) (n w : ℕ) (x : weight (K:=K) (A:=A) u n (w+1)) :
    exteriorGradeD b hb u n w (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (⟨frameExteriorD b n x.1,exteriorD_weight b hb u n (w+1) x.2⟩ : weight (K:=K) (A:=A) u (n+1) (w+1)) := rfl

end
end BinomialPowerSums.CrossingResidue
