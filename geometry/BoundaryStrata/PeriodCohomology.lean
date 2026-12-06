import BoundaryStrata.PeriodOpen
import BinomialPowerSums.DerivedOpenDirectImage
import BinomialPowerSums.OpenStratumHypercohomologyReduction

/-! # The period connections on a smooth proper compactification

For each nonempty face we take the derived direct image of its complex of
de Rham sheaves under the actual resolved open immersion. Its derived global
sections compute the original open-stratum hypercohomology. The connection
on this realization is transported through that comparison.
-/
namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory RelativeTopDeRham AffineRegular FaceStratumDeRham
  FaceStratumCech PeriodSubquotient DerivedOpenDirectImage
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k] {t c : ℕ}
variable (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
variable (hB : restrictPolynomial v B ≠ 0)

private abbrev forms := boundedSheafComplex (stratumSheafComplex B (selectedFaces v))
private abbrev openObject :=
  DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (forms B v))

/-- The object on the resolved proper ambient is the derived direct image of
the de Rham complex of its actual boundary complement. -/
def puncturedObject := (direct k (stratumMap B v hB).base).rightDerivedFunctorPlus.obj (openObject B v)

/-- Cohomology on the smooth proper compactification with this coefficient complex. -/
def puncturedH (n : ℤ) : ModuleCat.{0} k :=
  (DerivedCategory.homologyFunctor _ n).obj
    (((sections k _).rightDerivedFunctorPlus.obj (puncturedObject B v hB)).obj)

def puncturedComparison (n : ℤ) :
    puncturedH B v hB n ≅ hypercohomology (stratumSheafComplex B (selectedFaces v)) n := by
  have := stratumMap_isOpenImmersion B v hB
  have := direct_preserves_injectives k (stratumMap B v hB).base (stratumMap B v hB).isOpenEmbedding
  exact (DerivedCategory.homologyFunctor _ n).mapIso
    ((DerivedCategory.Plus.ι (C := ModuleCat k)).mapIso (comparison k (stratumMap B v hB).base (forms B v)))

variable [Differential k]

def puncturedConnection (n : ℕ) : Connection k (puncturedH B v hB n) :=
  (stratumHyperConnection B (selectedFaces v) n).transport
    (puncturedComparison B v hB n).symm.toLinearEquiv

theorem punctured_horizontal (n : ℕ) :
    (stratumHyperConnection B (selectedFaces v) n).Horizontal (puncturedConnection B v hB n)
      (puncturedComparison B v hB n).symm.toLinearEquiv.toLinearMap :=
  Connection.transport_horizontal _ _

/-- The Serre condition on a compactified stratum is equivalent to the
condition on its affine de Rham hypercohomology. -/
theorem punctured_mem_iff (P : DifferentialProperty.{0,0} k) (hP : SerreClosed P) (n : ℕ) :
    P (puncturedConnection B v hB n) ↔ P (stratumHyperConnection B (selectedFaces v) n) := by
  let e := (puncturedComparison B v hB n).symm.toLinearEquiv
  let D := stratumHyperConnection B (selectedFaces v) n
  have hf : (D.transport e).Horizontal D e.symm.toLinearMap := by
    intro x
    change e.symm (e (D.deriv (e.symm x))) = D.deriv (e.symm x)
    exact e.symm_apply_apply _
  exact ⟨hP.equiv _ _ e.symm hf, hP.equiv _ _ e (D.transport_horizontal e)⟩

end
end BinomialPowerSums.BoundaryResolution
