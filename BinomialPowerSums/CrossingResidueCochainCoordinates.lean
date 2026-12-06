import BinomialPowerSums.CrossingResidueCofactor
import BinomialPowerSums.CrossingResidueIncidence
import BinomialPowerSums.CartierCrossingResidue

/-! # The exterior differential in squarefree residue coordinates

Each surviving face component only receives derivatives in directions
outside its marked subset. This gives an explicit cochain formula
before changing to the normal-first orientation on that face. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open CartierCrossing ProductLogResidue.SplitLaurent RelativeTopDeRham KaehlerDifferential
open scoped Classical ExteriorAlgebra
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d n w : ℕ}

/-- The lift of the residue coefficient of dω. Only the unmarked
positions differentiate the coefficient on a fixed stratum. -/
def residueCoefficientD (b : Module.Basis (Fin d) A Ω[A⁄K])
    (c : (s : Fin n ↪o Fin d) → SlotFamily n w → A) (s : Fin (n+1) ↪o Fin d)
    (T : SlotFamily (n+1) w) : A :=
  ∑ i : {j : Fin (n+1) // j∉T.1}, (-1:ℤ)^i.1.val •
    frameDerivative b (s i.1) (c (omitDirection s i.1) (omitMarked i.1 T i.2))

/-- The de Rham derivative of a form in the coefficient presentation
has the stated presentation in the next degree, for any system of lifts. -/
theorem formCoordinates_exteriorD_residue (p:A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
    (hr : ∀ j,algebraMap A S (r j)=(u j:S)) (hdt : ∀ j,b (normal j)=D K A (r j))
    (c : (s : Fin n ↪o Fin d) → SlotFamily n w → A)
    (x : ⋀[S]^n Ω[S⁄K]) (hx : ∀ s,formCoordinates (logBasis p normal b u) n x s =
      algebraMap A S (insertSum (fun j => chartFactor normal r (s j)) Finset.univ w (c s)))
    (s : Fin (n+1) ↪o Fin d) :
    formCoordinates (logBasis p normal b u) (n+1) (frameExteriorD (logBasis p normal b u) n x) s =
      algebraMap A S (insertSum (fun j => chartFactor normal r (s j)) Finset.univ w (residueCoefficientD b c s)) := by
  let f := fun j => chartFactor normal r (s j)
  let F (i : Fin (n+1)) (T : SlotFamily n w) : A :=
    (-1:ℤ)^i.val • (monomial f Finset.univ (insertMarked i T).1 * frameDerivative b (s i) (c (omitDirection s i) T))
  rw [exteriorD_residue_coefficients p normal b r u hr hdt w c x hx s]
  calc
    _ = algebraMap A S (∑ i,∑ T,F i T) := by
      simp only [F,f,map_sum,map_zsmul,Finset.smul_sum,insertMarked]
    _ = algebraMap A S (∑ T : SlotFamily (n+1) w, ∑ i : {j:Fin (n+1) // j∉T.1},F i.1 (omitMarked i.1 T i.2)) :=
      congrArg (algebraMap A S) (sum_residueIncidence F)
    _ = _ := by
      apply congrArg (algebraMap A S)
      change _ = ∑ T : SlotFamily (n+1) w,monomial f Finset.univ T.1 * residueCoefficientD b c s T
      apply Finset.sum_congr rfl
      intro T _
      rw [residueCoefficientD,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [F,insert_omitMarked,zsmul_eq_mul]
      ring

end
end BinomialPowerSums.CrossingResidue
