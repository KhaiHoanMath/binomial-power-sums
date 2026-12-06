import BinomialPowerSums.FaceDiagonal

/-! # The linear isomorphism on closed-face cohomology

The ordinary mapping-cone differential gives surjectivity and detection
of coboundaries for the relative inclusion. Here these statements give
a linear equivalence on the quotient of cocycles by boundaries.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)
/-- Cohomology as cycles modulo incoming boundaries. -/
abbrev LinearCohom {X Y Z : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] (i : X →ₗ[K] Y) (d : Y →ₗ[K] Z) :=
  (LinearMap.ker d) ⧸ PeriodSubquotient.boundariesInCycles i d

/-- The quotient of relative cocycles by relative coboundaries in degree
`lastDegree (n+1) q = q+n+1`. -/
abbrev RelativeH (n q : ℕ) := LinearCohom (lastD B n q) (lastD B (n+1) q)

/-- Positive-degree cohomology of the ordinary closed-face total. -/
abbrev FaceH (n q : ℕ) := LinearCohom (faceLinearD B n q) (faceLinearD B (n+1) q)

private def mapLinearCohom {X Y Z X' Y' Z' : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y'] [AddCommGroup Z'] [Module K Z']
    (i : X →ₗ[K] Y) (d : Y →ₗ[K] Z) (i' : X' →ₗ[K] Y') (d' : Y' →ₗ[K] Z')
    (f : X →ₗ[K] X') (g : LinearMap.ker d →ₗ[K] LinearMap.ker d')
    (hf : ∀ (x : X) (a : LinearMap.ker d), i x = a.1 → i' (f x) = (g a).1) :
    LinearCohom i d →ₗ[K] LinearCohom i' d' :=
  (PeriodSubquotient.boundariesInCycles i d).mapQ (PeriodSubquotient.boundariesInCycles i' d') g <| by
    rintro a ⟨x,hx⟩
    exact ⟨f x,hf x a hx⟩

/-- Inclusion of a relative cocycle as a cohomology class of the whole closed-face total. -/
def faceComparison (n q : ℕ) : RelativeH B n q →ₗ[K] FaceH B n q :=
  mapLinearCohom (lastD B n q) (lastD B (n+1) q) (faceLinearD B n q) (faceLinearD B (n+1) q)
    (includeLastLinear B n q) (cycleInclusion B (n+1) q) fun x _a hx =>
    (faceD_includeLast B n q x).trans (congrArg (includeLast B (n+1) q) hx)

set_option maxHeartbeats 800000 in
/-- The map induced by inclusion of the relative complex in the affine
summand is a linear isomorphism on positive-degree cohomology. -/
def relativeFaceCohomologyEquiv (n q : ℕ) : RelativeH B n q ≃ₗ[K] FaceH B n q :=
  LinearEquiv.ofBijective (faceComparison B n q) <| by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (cycleInclusion B (n+1) q a) = (0 : FaceH B n q) at hx
      obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact faceD_reflects_boundary B n q a.1 a.2 b hb
    · intro y
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨a,ha,b,hb⟩ := faceD_relative_representative B n q z.1 z.2
      refine ⟨Submodule.Quotient.mk (⟨a,ha⟩ : LinearMap.ker (lastD B (n+1) q)),?_⟩
      change Submodule.Quotient.mk (cycleInclusion B (n+1) q ⟨a,ha⟩) = Submodule.Quotient.mk z
      apply (Submodule.Quotient.eq' _).mpr
      refine ⟨b,?_⟩
      change faceD B n q b = -(includeLast B (n+1) q a) + z.1
      rw [← hb]
      abel

/-- Identify the last-summand indexing with the usual degrees of the
original affine relative de Rham complex. -/
def ordinaryRelativeHAt (n q m : ℕ) (h : q+n = m) : RelativeH B n q ≃ₗ[K]
    LinearCohom (affineRelativeD B m) (affineRelativeD B (m+1)) := by
  induction n generalizing q m with
  | zero =>
    subst m
    exact LinearEquiv.refl K _
  | succ n ih => exact ih (q+1) m (by omega)

/-- The original affine relative de Rham cohomology in degree n+1 is
linearly isomorphic to the cohomology of the entire closed-face total. -/
def affineRelativeFaceCohomologyEquiv (n : ℕ) :
    LinearCohom (affineRelativeD B n) (affineRelativeD B (n+1)) ≃ₗ[K] FaceH B n 0 :=
  (ordinaryRelativeHAt B n 0 n (Nat.zero_add n)).symm.trans (relativeFaceCohomologyEquiv B n 0)

end
end BinomialPowerSums.FaceStratumCech
