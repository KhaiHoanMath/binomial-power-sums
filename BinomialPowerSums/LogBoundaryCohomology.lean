import BinomialPowerSums.LogBoundaryGraded
import BinomialPowerSums.FaceCohomologyComparison

/-! # Passing the local logarithmic comparison to cohomology

A logarithmic cocycle is an ambient cycle in the specified submodule;
its logarithmic boundaries have a primitive in the corresponding
submodule one degree earlier. The induced linear equivalence below is
the inclusion on representatives. -/
namespace BinomialPowerSums.LogBoundary
noncomputable section
variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- Cycles in Q modulo boundaries admitting a primitive in P. -/
abbrev subcomplexCohom (i : X →ₗ[K] Y) (d : Y →ₗ[K] Z) (P : Submodule K X) (Q : Submodule K Y) :=
  gradedQuotient (Q.comap (LinearMap.ker d).subtype) ((P.map i).comap (LinearMap.ker d).subtype)

/-- The inclusion of a subcomplex induces an isomorphism when every
ambient cycle has a cohomologous subcomplex representative and every
subcomplex cocycle which bounds admits a subcomplex primitive. -/
def inclusionCohomEquiv (i : X →ₗ[K] Y) (d : Y →ₗ[K] Z) (P : Submodule K X) (Q : Submodule K Y)
    (hrep : ∀ x, d x = 0 → ∃ y ∈ Q, d y = 0 ∧ ∃ z, i z = x-y)
    (hprim : ∀ x ∈ Q, d x = 0 → ∀ z, i z = x → ∃ y ∈ P, i y = x) :
    subcomplexCohom i d P Q ≃ₗ[K] FaceStratumCech.LinearCohom i d := by
  let C := Q.comap (LinearMap.ker d).subtype
  let M := PeriodSubquotient.boundariesInCycles i d
  let f := M.mkQ.comp C.subtype
  apply gradedQuotientEquiv f
  · ext x
    change Submodule.Quotient.mk (x.1 : LinearMap.ker d) = (0 : FaceStratumCech.LinearCohom i d) ↔
      ∃ y ∈ P, i y = x.1.1
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z,hz⟩
      exact hprim x.1 x.2 x.1.2 z hz
    · rintro ⟨z,_,hz⟩
      exact ⟨z,hz⟩
  · intro x
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective M x
    obtain ⟨y,hy,hd,z,hz⟩ := hrep a.1 a.2
    refine ⟨⟨⟨y,hd⟩,hy⟩,?_⟩
    change Submodule.Quotient.mk (⟨y,hd⟩ : LinearMap.ker d) = Submodule.Quotient.mk a
    apply (Submodule.Quotient.eq' _).mpr
    refine ⟨z,?_⟩
    change i z = -y + a.1
    rw [hz]
    abel

end
end BinomialPowerSums.LogBoundary
