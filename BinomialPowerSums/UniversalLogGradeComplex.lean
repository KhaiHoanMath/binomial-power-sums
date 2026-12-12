import BinomialPowerSums.UniversalLogGradeDifferential

/-! # Positive pole-weight quotients as cochain complexes -/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open CategoryTheory
universe u
variable {K A S J : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]

/-- The successive quotient of the pole filtration in positive weight
w+1 with the differential induced by the universal differential. -/
def universalGradeComplex (v : J → Sˣ) (w : ℕ) : CochainComplex (ModuleCat.{u} K) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of K (weightGraded (K:=K) (A:=A) v n w))
    (fun n => ModuleCat.ofHom (universalGradeD (K:=K) (A:=A) v n w)) fun n =>
      ModuleCat.hom_ext (LinearMap.ext (universalGradeD_sq (K:=K) (A:=A) v n w))

theorem universalGradeComplex_d (v : J → Sˣ) (w n : ℕ) :
    (universalGradeComplex (K:=K) (A:=A) v w).d n (n+1) =
      ModuleCat.ofHom (universalGradeD (K:=K) (A:=A) v n w) := by
  simp only [universalGradeComplex,CochainComplex.of_d]

end
end BinomialPowerSums.LogBoundary
