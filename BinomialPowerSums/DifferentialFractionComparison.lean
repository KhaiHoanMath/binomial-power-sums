import BinomialPowerSums.EtaleDerivations
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Extending differential comparisons to fraction fields

Localization extends a derivation uniquely to the fraction field.
Consequently an isomorphism of differential domains induces an
isomorphism of differential fraction fields.
-/

namespace BinomialPowerSums.DifferentialFraction

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {R : Type*} [CommRing R] [IsDomain R] [Differential R]

omit [IsDomain R] [Differential R] in
private theorem fraction_formallyEtale : Algebra.FormallyEtale R (FractionRing R) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)

/-- The unique extension of a domain's derivation to its fraction field. -/
@[instance_reducible] def differential : Differential (FractionRing R) := by
  have := fraction_formallyEtale (R := R)
  exact ⟨RelativePeriodAlgebra.liftEtale (FractionRing R)
    (Differential.deriv : Derivation ℤ R R)⟩

attribute [local instance] differential

omit [IsDomain R] in
@[simp] theorem derivative_algebraMap (a : R) :
    (algebraMap R (FractionRing R) a)′ = algebraMap R (FractionRing R) a′ := by
  have := fraction_formallyEtale (R := R)
  exact RelativePeriodAlgebra.liftEtale_algebraMap (FractionRing R) Differential.deriv a

omit [IsDomain R] in
theorem differentialAlgebra : DifferentialAlgebra R (FractionRing R) :=
  ⟨derivative_algebraMap⟩

omit [IsDomain R] [Differential R] in
/-- The canonical inclusion into the fraction ring, over any coefficient ring. -/
def inclusion {K : Type*} [CommRing K] [Algebra K R] : R →ₐ[K] FractionRing R :=
  IsScalarTower.toAlgHom K R (FractionRing R)

omit [Differential R] in
/-- Extend an injective algebra map from a domain to its fraction field. -/
def embedding {K L : Type*} [CommRing K] [Field L] [Algebra K R] [Algebra K L]
    (g : R →ₐ[K] L) (hg : Function.Injective g) : FractionRing R →ₐ[K] L :=
  IsFractionRing.liftAlgHom hg

omit [Differential R] in
@[simp] theorem embedding_algebraMap {K L : Type*} [CommRing K] [Field L]
    [Algebra K R] [Algebra K L] (g : R →ₐ[K] L) (hg : Function.Injective g) (a : R) :
    embedding g hg (algebraMap R (FractionRing R) a) = g a :=
  IsFractionRing.lift_algebraMap (g := g.toRingHom) hg a

variable {K T : Type*} [CommRing K] [CommRing T] [IsDomain T]
  [Algebra K R] [Algebra K T] [Differential T]

/-- The field isomorphism induced by an algebra isomorphism of domains. -/
def equivalence (e : R ≃ₐ[K] T) : FractionRing R ≃ₐ[K] FractionRing T :=
  IsFractionRing.algEquivOfAlgEquiv e

omit [IsDomain R] [Differential R] [IsDomain T] [Differential T] in
@[simp] theorem equivalence_algebraMap (e : R ≃ₐ[K] T) (a : R) :
    equivalence e (algebraMap R (FractionRing R) a) =
      algebraMap T (FractionRing T) (e a) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap e a

/-- The induced fraction-field isomorphism is differential. -/
theorem equivalence_differential (e : R ≃ₐ[K] T)
    (he : ∀ a : R, e a′ = (e a)′) (x : FractionRing R) :
    equivalence e x′ = (equivalence e x)′ := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  simp only [Derivation.leibniz_div,smul_eq_mul,derivative_algebraMap,
    map_div₀,map_mul,map_sub,map_inv₀,map_pow,equivalence_algebraMap,he]

omit [CommRing T] [IsDomain T] [Algebra K T] [Differential T] in
/-- A differential embedding of a domain into a field extends to a
differential embedding of its fraction field. -/
theorem lift_differential {L : Type*} [Field L] [Algebra K L] [Differential L]
    (g : R →ₐ[K] L) (hg : Function.Injective g)
    (hdg : ∀ a : R, g a′ = (g a)′) (x : FractionRing R) :
    IsFractionRing.liftAlgHom hg x′ =
      (IsFractionRing.liftAlgHom hg x : L)′ := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  simp only [IsFractionRing.coe_liftAlgHom,Derivation.leibniz_div,smul_eq_mul,
    derivative_algebraMap,map_div₀,map_mul,map_sub,map_inv₀,map_pow,
    IsFractionRing.lift_algebraMap]
  change (g b)⁻¹ ^ 2 * (g b * g a′ - g a * g b′) =
    (g b)⁻¹ ^ 2 * (g b * (g a)′ - g a * (g b)′)
  rw [hdg,hdg]

omit [CommRing T] [IsDomain T] [Algebra K T] [Differential T] in
theorem embedding_differential {L : Type*} [Field L] [Algebra K L] [Differential L]
    (g : R →ₐ[K] L) (hg : Function.Injective g)
    (hdg : ∀ a : R, g a′ = (g a)′) (x : FractionRing R) :
    embedding g hg x′ = (embedding g hg x)′ :=
  lift_differential g hg hdg x

end
end BinomialPowerSums.DifferentialFraction
