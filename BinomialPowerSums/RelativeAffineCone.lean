import BinomialPowerSums.RelativeConeComparison
import BinomialPowerSums.RelativeCoordinateComplex
import BinomialPowerSums.PeriodLinearCombinations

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

section Parameter

open PeriodSubquotient
open RelativePeriodAlgebra hiding coordinate
open scoped Differential
variable [Differential K] (B : MvPolynomial (Index t c) K)
attribute [local instance 2000] Ring.toIntAlgebra

private def coefficientConnection : Connection K (OpenRing B) where
  deriv := (parameterDerivative (polarPolynomial B)).toLinearMap.toAddMonoidHom
  leibniz a v := by
    change parameterDerivative _ (a • v) = a′ • v + a • parameterDerivative (polarPolynomial B) v
    simp only [Algebra.smul_def, Derivation.leibniz, parameter_algebraMap, Algebra.algebraMap_self_apply]
    ring

/-- Differentiate a normal component on a facet by differentiating any
representative in the open coordinate ring. -/
private def endpointConnection (z : OpenRing B) (hz : parameterDerivative (polarPolynomial B) z = 0) :
    Connection K (OpenRing B ⧸ Ideal.span ({z} : Set (OpenRing B))) := by
  let I : Ideal (OpenRing B) := Ideal.span {z}
  let D := parameterDerivative (polarPolynomial B)
  have hs (a : OpenRing B) (ha : a ∈ I) : D a ∈ I := by
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [Ideal.mem_span_singleton]
    use D g
    simp [D.leibniz, hz, smul_eq_mul, D]
  let q := (Ideal.Quotient.mkₐ K I).toLinearMap
  let dq := QuotientAddGroup.lift I.toAddSubgroup (q.toAddMonoidHom.comp (coefficientConnection B).deriv)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hs a ha))
  refine { deriv := dq, leibniz := ?_ }
  intro a v
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  change q ((coefficientConnection B).deriv (a • x)) =
    a′ • q x + a • q ((coefficientConnection B).deriv x)
  rw [(coefficientConnection B).leibniz, map_add, map_smul, map_smul]

private def facetPairConnection (j : Fin c) :=
  (endpointConnection B (coordinate B (.inr j)) (parameter_coordinate _ _)).prod
    (endpointConnection B (1-coordinate B (.inr j)) (by rw [map_sub, Derivation.map_one_eq_zero, show parameterDerivative _ (coordinate B (.inr j)) = 0 from parameter_coordinate _ _, sub_zero]))

private def facetConnection : Connection K (FacetValues (coordinate B)) where
  deriv :=
    { toFun := fun v j => (facetPairConnection B j).deriv (v j)
      map_zero' := funext (fun j => (facetPairConnection B j).deriv.map_zero)
      map_add' := fun v w => funext (fun j => (facetPairConnection B j).deriv.map_add (v j) (w j)) }
  leibniz a v := funext fun j => (facetPairConnection B j).leibniz a (v j)

private def coneCoefficients := (coefficientConnection B).prod (facetConnection B)

private theorem topBoundary_stable : (coneCoefficients B).Stable
    (LinearMap.range ((topDifferential (fiberDerivative (polarPolynomial B))).prod
      (normalTrace (K:=K) (coordinate B)))) := by
  rintro v ⟨g,rfl⟩
  refine ⟨fun i => parameterDerivative (polarPolynomial B) (g i), Prod.ext ?_ rfl⟩
  change topDifferential _ _ = parameterDerivative (polarPolynomial B) (topDifferential _ g)
  rw [topDifferential_apply, topDifferential_apply, map_sum]
  apply Finset.sum_congr rfl
  exact fun i _ => (parameter_fiber_commute _ i (g i)).symm

/-- The natural connection on the top cone differentiates its ambient coefficient
and the values on each facet, then passes to simultaneous coboundaries. -/
def topConeConnection : Connection K (ConeTop (topDifferential (fiberDerivative (polarPolynomial B)))
    (normalTrace (coordinate B))) :=
  (coneCoefficients B).quotient _ (topBoundary_stable B)

/-- Top relative classes identify horizontally with the two-term top cone. -/
theorem openTopRestrictionEquiv_horizontal :
    (openConnection B).Horizontal (topConeConnection B) (openTopRestrictionEquiv B).toLinearMap := by
  intro v
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change Submodule.Quotient.mk (parameterDerivative (polarPolynomial B) a, 0) =
    Submodule.Quotient.mk (parameterDerivative (polarPolynomial B) a, (facetConnection B).deriv 0)
  rw [map_zero]

variable {k : ℕ} (e : Index t c ≃ Fin (k+2))

/-- The same coefficientwise connection descends modulo the full cone
coboundaries, including exterior derivatives of preceding face forms. -/
def fullTopConeConnection : Connection K
    ((OpenRing B × FacetValues (coordinate B)) ⧸ LinearMap.range
      (coneBoundary (topDifferential (fiberDerivative (polarPolynomial B))) (normalTrace (coordinate B))
        (faceExteriorDerivative (coordinate B) (previousDifferential B e) (lowerRelative B e) (previous_relative B e)))) := by
  apply (coneCoefficients B).quotient
  rw [range_coneBoundary _ _ (previousDifferential B e) (lowerRelative B e).mkQ _
    (Submodule.Quotient.mk_surjective _) (previous_squared B e) (fun _ => rfl)]
  exact topBoundary_stable B

/-- The complete top mapping-fiber comparison respects the connections induced
by coefficientwise differentiation on the actual open pair and its facets. -/
theorem affineTopConeEquiv_horizontal :
    (openConnection B).Horizontal (fullTopConeConnection B e) (affineTopConeEquiv B e).toLinearMap := by
  intro v
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change Submodule.Quotient.mk (parameterDerivative (polarPolynomial B) a, 0) =
    Submodule.Quotient.mk (parameterDerivative (polarPolynomial B) a, (facetConnection B).deriv 0)
  rw [map_zero]

end Parameter

end
end BinomialPowerSums.RelativeCone
