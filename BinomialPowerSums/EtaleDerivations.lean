import Mathlib.RingTheory.Etale.Kaehler

/-! # Extending a derivation across a formally étale algebra

The identification of Kähler differentials with their base change gives an
extension with values in any module over the new algebra. Its uniqueness also
applies when comparing two derivatives after a further specialization.
-/

namespace BinomialPowerSums.RelativePeriodAlgebra

open KaehlerDifferential

noncomputable section
variable {R A : Type*} (S : Type*) [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S] [Algebra.FormallyEtale A S]
variable {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [Module S N]
  [IsScalarTower R A N] [IsScalarTower R S N] [IsScalarTower A S N]

/-- An étale base change gives a unique extension of every module-valued derivation. -/
def etaleDerivationEquiv : Derivation R A N ≃ Derivation R S N :=
  (linearMapEquivDerivation R A).symm.toEquiv.trans <|
  (LinearMap.liftBaseChangeEquiv S).toEquiv.trans <|
  ((tensorKaehlerEquivOfFormallyEtale R A S).arrowCongr (LinearEquiv.refl S N)).toEquiv.trans <|
  (linearMapEquivDerivation R S).toEquiv

@[simp] theorem etaleDerivationEquiv_algebraMap (d : Derivation R A N) (a : A) :
    etaleDerivationEquiv S d (algebraMap A S a) = d a := by
  change d.liftKaehlerDifferential.liftBaseChange S
    ((tensorKaehlerEquivOfFormallyEtale R A S).symm (D R S (algebraMap A S a))) = d a
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_one_tmul,
    Derivation.liftKaehlerDifferential_comp_D]

/-- Derivations on a formally étale extension agree if they agree on the base algebra. -/
theorem etale_derivation_ext (d e : Derivation R S N)
    (h : ∀ a : A, d (algebraMap A S a) = e (algebraMap A S a)) : d = e := by
  obtain ⟨d, rfl⟩ := (etaleDerivationEquiv (R := R) (A := A) S).surjective d
  obtain ⟨e, rfl⟩ := (etaleDerivationEquiv (R := R) (A := A) S).surjective e
  congr 1
  ext a
  simpa using h a

/-- Extend a ring-valued derivation to the new ring. -/
def liftEtale (d : Derivation R A A) : Derivation R S S :=
  etaleDerivationEquiv S ((Algebra.linearMap A S).compDer d)

@[simp] theorem liftEtale_algebraMap (d : Derivation R A A) (a : A) :
    liftEtale S d (algebraMap A S a) = algebraMap A S (d a) :=
  etaleDerivationEquiv_algebraMap S _ _

end
end BinomialPowerSums.RelativePeriodAlgebra
