import BinomialPowerSums.DivisorialAdapted

/-! # Adapted charts on an open subscheme

An affine chart in an open subscheme is also an affine chart of the
ambient scheme. Its ring of functions is unchanged. The two structure maps
from the base field agree by functoriality of restriction.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) (W : X.Opens) (V : (W : Scheme).Opens)
set_option backward.isDefEq.respectTransparency false

/-- Restriction of the structure map to an open of an open. -/
theorem openChartAlgebra :
    (inferInstance : Algebra K ((SchemeForms.regularAlgebras (W.ι ≫ p)).obj (op V))) =
      (inferInstance : Algebra K ((SchemeForms.regularAlgebras p).obj (op (W.ι ''ᵁ V)))) := by
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ (W.ι ≫ p).appLE ⊤ V le_top).hom.toAlgebra =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ (W.ι ''ᵁ V) le_top).hom.toAlgebra
  rw [Scheme.Hom.comp_appLE, Scheme.Opens.ι_appLE]
  rfl

/-- Flat, formally étale coordinates on the nested chart retain the same base field. -/
theorem openChartEtale {n : ℕ} (v : Fin n → Γ((W : Scheme), V))
    (h : letI : Algebra K Γ((W : Scheme), V) := (inferInstance : Algebra K ((SchemeForms.regularAlgebras (W.ι ≫ p)).obj (op V)))
         (MvPolynomial.aeval (R := K) v).toRingHom.FormallyEtale ∧
           (MvPolynomial.aeval (R := K) v).toRingHom.Flat) :
    letI : Algebra K Γ((W : Scheme), V) := (inferInstance : Algebra K ((SchemeForms.regularAlgebras p).obj (op (W.ι ''ᵁ V))))
    (MvPolynomial.aeval (R := K) v).toRingHom.FormallyEtale ∧
      (MvPolynomial.aeval (R := K) v).toRingHom.Flat := by
  rw [← openChartAlgebra p W V]
  exact h

variable {p W V} {U : X.Opens}

/-- A chart adapted to the inverse image of the complement is adapted on
the same open regarded as an open of the whole scheme. -/
def Adapted.ofOpen (C : Adapted (W.ι ≫ p) (W.ι ⁻¹ᵁ U) V) :
    Adapted p U (W.ι ''ᵁ V) where
  affine := C.affine.image_of_isOpenImmersion W.ι
  dim := C.dim
  I := C.I
  finite := C.finite
  coords := C.coords
  normal := C.normal
  etale := openChartEtale p W V C.coords C.etale
  prime := C.prime
  regular := C.regular
  cut := by
    have e : W.ι ''ᵁ V ⊓ U = W.ι ''ᵁ (V ⊓ W.ι ⁻¹ᵁ U) := by
      apply Opens.ext
      exact (Set.image_inter_preimage _ _ _).symm
    rw [e, C.cut, Scheme.image_basicOpen, Scheme.Opens.ι_appIso]
    rfl

end
end BinomialPowerSums.DivisorialLog
