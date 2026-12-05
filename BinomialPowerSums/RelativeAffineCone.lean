import BinomialPowerSums.RelativeConeComparison
import BinomialPowerSums.RelativeCoordinateComplex

/-! # The cone of restriction on the polar-open torus–cube

In each degree the image of restriction is represented by ambient forms
modulo the forms vanishing on the coordinate faces. The exterior derivative
descends to these quotients. Their relative mapping fiber and the complex of
face-vanishing forms have the same cohomology. In top degree the facet values
are independent, and the preceding boundary differential is explicit.
-/

namespace BinomialPowerSums.RelativeCone

open RelativeTopDeRham

noncomputable section
variable {K : Type*} [Field K] {t c : ℕ}

/-- Extendable forms on the union of the coordinate faces. -/
abbrev FaceForm (B : MvPolynomial (Index t c) K) (k : ℕ) :=
  CoordinateForm (t+c) k (OpenRing B) ⧸ AffineRelativeForms B k

/-- Restrictions of ambient forms, modulo their common kernel. -/
def restrictForm (B : MvPolynomial (Index t c) K) (k : ℕ) :
    CoordinateForm (t+c) k (OpenRing B) →ₗ[K] FaceForm B k :=
  (AffineRelativeForms B k).mkQ

/-- The differential on extendable forms on the union of the faces. -/
def restrictD (B : MvPolynomial (Index t c) K) (k : ℕ) : FaceForm B k →ₗ[K] FaceForm B (k+1) :=
  (AffineRelativeForms B k).mapQ (AffineRelativeForms B (k+1)) (affineD B k)
    (fun w hw => (affineRelativeD B k ⟨w,hw⟩).property)

theorem restrictD_squared (B : MvPolynomial (Index t c) K) (k : ℕ) (w : FaceForm B k) :
    restrictD B (k+1) (restrictD B k w) = 0 := by
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change (AffineRelativeForms B (k+2)).mkQ (affineD B (k+1) (affineD B k f)) = 0
  rw [affineD_squared, map_zero]

/-- In every degree with two preceding terms, the complex of relative
coordinate forms and the mapping fiber of restriction to extendable face
forms have canonically isomorphic cohomology. -/
def affineKernelConeEquiv (B : MvPolynomial (Index t c) K) (k : ℕ) :
    KernelCohomology (affineD B (k+1)) (affineD B (k+2)) (restrictForm B (k+1)) (restrictForm B (k+2)) ≃ₗ[K]
    ConeCohomology (affineD B (k+1)) (affineD B (k+2)) (restrictForm B (k+1)) (restrictForm B (k+2))
      (restrictD B k) (restrictD B (k+1)) :=
  kernelConeEquiv (affineD B k) _ _ (restrictForm B k) _ _ _ _
    (affineD_squared B) (affineD_squared B) (fun _ => rfl) (fun _ => rfl)
    (Submodule.Quotient.mk_surjective _) (Submodule.Quotient.mk_surjective _)

section Top

variable {k : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin (k+2))

private abbrev delta (i : Fin (k+2)) := RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) (e.symm i)

/-- The differential from degree two below the top, in signed normal
components ordered by e. -/
def previousDifferential : CoordinateForm (k+2) k (OpenRing B) →ₗ[K] (Index t c → OpenRing B) where
  toFun w i := signedComponent (coordinateD (delta B e) w) (e i)
  map_add' f g := by ext i; simp [signedComponent, smul_add]
  map_smul' a w := by ext i; simp [signedComponent]

private def lowerRelative :=
  relativeCoordinateForms K (fun j : Fin c => e (.inr j)) (fun j => coordinate B (.inr j)) k

private theorem previous_relative : lowerRelative B e ≤
    LinearMap.ker ((normalTrace (K:=K) (coordinate B)).comp (previousDifferential B e)) := by
  intro w hw
  change normalTrace (K:=K) (coordinate B) (previousDifferential B e w) = 0
  rw [normalTrace_zero_iff]
  intro j
  apply (faceFactor_dvd_iff _ _).mp
  have ht (i : Fin (k+2)) (j : Fin c) (hij : i ≠ e (.inr j)) :
      delta B e i (coordinate B (.inr j)) = 0 := by
    have hne : (.inr j : Index t c) ≠ e.symm i := fun h => hij ((e.symm_apply_eq.mp h.symm))
    change RelativePeriodAlgebra.fiberDerivative _ _ (algebraMap _ _ (MvPolynomial.X (.inr j) : MvPolynomial (Index t c) K)) = 0
    rw [RelativePeriodAlgebra.fiberDerivative_algebraMap, MvPolynomial.pderiv_X_of_ne hne, map_zero]
  have hd := coordinateD_relative (delta B e) _ _ ht hw
  have hv := hd (e (.inr j)).succAboveOrderEmb j (Fin.succAbove_ne (e (.inr j)))
  rw [← Ideal.mem_span_singleton]
  exact (Ideal.span {coordinate B (.inr j) * (1-coordinate B (.inr j))}).toAddSubgroup.zsmul_mem
    (Ideal.mem_span_singleton.mpr hv) _

private theorem previous_squared (w : CoordinateForm (k+2) k (OpenRing B)) :
    topDifferential (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B)) (previousDifferential B e w) = 0 := by
  rw [topDifferential_apply]
  have hz := congrFun (coordinateD_squared (delta B e) (fun i j =>
    RelativePeriodAlgebra.fiber_fiber_commute _ _ _) w) (OrderIso.refl (Fin (k+2))).toOrderEmbedding
  rw [coordinateD_top] at hz
  have he := e.sum_comp (fun i => delta B e i (signedComponent (coordinateD (delta B e) w) i))
  simpa only [previousDifferential,LinearMap.coe_mk,AddHom.coe_mk,delta,Equiv.symm_apply_apply,Pi.zero_apply] using he.trans hz

/-- In every dimension at least two, the full top cone quotient for extendable
face forms computes the top relative class. The boundary includes both the
normal trace of a primitive and the differential of a preceding face form. -/
def affineTopConeEquiv :=
  fullTopRestrictionEquiv (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B))
    (previousDifferential B e) (lowerRelative B e) (previous_relative B e) (previous_squared B e)

end Top
end
end BinomialPowerSums.RelativeCone
