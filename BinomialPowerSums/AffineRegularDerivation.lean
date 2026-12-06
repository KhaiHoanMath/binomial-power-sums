import BinomialPowerSums.RelativePeriodAlgebra
import Mathlib.AlgebraicGeometry.StructureSheaf

/-! # Derivations of regular functions on an affine spectrum

A derivation of a ring acts on every open set of its spectrum. The quotient
rule in the local rings shows that the resulting pointwise derivative of a
regular section is regular. Restrictions commute with differentiation.
-/

namespace BinomialPowerSums.AffineRegular

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open RelativePeriodAlgebra

noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

universe u
variable {A : Type u} [CommRing A]

/-- The ring of regular sections of the structure sheaf on an open set. -/
abbrev Sections (U : Opens (PrimeSpectrum.Top A)) : Type u :=
  (Spec.structureSheaf A).obj.obj (op U)

/-- The elements inverted in the local ring at a point of the spectrum. -/
abbrev denominators (p : PrimeSpectrum A) := p.asIdeal.primeCompl

theorem localizedModule_isLocalization (S : Submonoid A) :
    IsLocalization S (LocalizedModule S A) := by
  apply (isLocalizedModule_iff_isLocalization' S _).mp
  exact (inferInstance : IsLocalizedModule S (LocalizedModule.mkLinearMap S A))

private theorem localizedModule_mk (S : Submonoid A) (a : A) (s : S) :
    let := localizedModule_isLocalization S
    LocalizedModule.mk a s = IsLocalization.mk' (LocalizedModule S A) a s := by
  let := localizedModule_isLocalization S
  dsimp only
  rw [IsLocalization.mk'_eq_mk', IsLocalizedModule.mk_eq_mk']
  rfl

/-- The extension of a derivation to a localization in the stalk model of the structure sheaf. -/
def localDerivation (D : Derivation ℤ A A) (S : Submonoid A) :
    Derivation ℤ (LocalizedModule S A) (LocalizedModule S A) := by
  let := localizedModule_isLocalization S
  let : Algebra.FormallyEtale A (LocalizedModule S A) :=
    Algebra.FormallyEtale.of_isLocalization S
  exact liftEtale (LocalizedModule S A) D

@[simp] theorem localDerivation_algebraMap (D : Derivation ℤ A A) (S : Submonoid A) (a : A) :
    localDerivation D S (algebraMap A _ a) = algebraMap A _ (D a) := by
  let := localizedModule_isLocalization S
  let : Algebra.FormallyEtale A (LocalizedModule S A) :=
    Algebra.FormallyEtale.of_isLocalization S
  exact liftEtale_algebraMap (LocalizedModule S A) D a

private theorem localDerivation_mk (D : Derivation ℤ A A) (S : Submonoid A) (a : A) (s : S) :
    localDerivation D S (LocalizedModule.mk a s) =
      LocalizedModule.mk ((s : A) * D a - a * D s) (s * s) := by
  let := localizedModule_isLocalization S
  rw [localizedModule_mk, localizedModule_mk]
  let T := LocalizedModule S A
  have h := quotient_rule (R := ℤ) (localDerivation D S) (IsLocalization.mk'_spec (S := T) a s)
  rw [localDerivation_algebraMap, localDerivation_algebraMap] at h
  have hu := IsLocalization.map_units T s
  apply (hu.pow 2).mul_left_cancel
  rw [h, pow_two, mul_comm _ (IsLocalization.mk' ..)]
  simpa only [Submonoid.coe_mul, map_mul, map_sub] using (IsLocalization.mk'_spec (S := T) ((s : A) * D a - a * D s) (s*s)).symm

/-- Apply the derivation in each local ring. Its local fraction is obtained
by differentiating one numerator and denominator on the same neighbourhood. -/
def derivSection (D : Derivation ℤ A A) (U : Opens (PrimeSpectrum.Top A))
    (f : Sections U) : Sections U :=
  ⟨fun x => localDerivation D (denominators x.1) (f.1 x), by
    intro x
    obtain ⟨V, hx, i, a, b, hf⟩ := f.2 x
    refine ⟨V, hx, i, b * D a - a * D b, b * b, fun y => ?_⟩
    obtain ⟨hb, hy⟩ := hf y
    refine ⟨(denominators y.1).mul_mem hb hb, ?_⟩
    exact (congrArg (localDerivation D (denominators y.1)) hy).trans
      (localDerivation_mk D (denominators y.1) a ⟨b, hb⟩)⟩

/-- Differentiating a regular function defines a derivation of its section ring. -/
def sectionDerivation (D : Derivation ℤ A A) (U : Opens (PrimeSpectrum.Top A)) :
    Derivation ℤ (Sections U) (Sections U) :=
  Derivation.mk' (({
    toFun := derivSection D U
    map_zero' := Subtype.ext (funext fun _ => map_zero _)
    map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _) } :
      Sections U →+ Sections U).toIntLinearMap) fun _ _ =>
        Subtype.ext (funext fun x => (localDerivation D (denominators x.1)).leibniz _ _)

@[simp] theorem sectionDerivation_algebraMap (D : Derivation ℤ A A) (U : Opens (PrimeSpectrum.Top A))
    (a : A) : sectionDerivation D U (algebraMap A _ a) = algebraMap A _ (D a) :=
  Subtype.ext (funext fun x => localDerivation_algebraMap D (denominators x.1) a)

/-- Differentiation commutes with the restriction map of the structure sheaf. -/
theorem sectionDerivation_res (D : Derivation ℤ A A) {U V : Opens (PrimeSpectrum.Top A)}
    (i : V ⟶ U) (f : Sections U) :
    (Spec.structureSheaf A).obj.map i.op (sectionDerivation D U f) =
      sectionDerivation D V ((Spec.structureSheaf A).obj.map i.op f) := rfl

/-- Commuting derivations still commute on each localization. -/
theorem localDerivation_commute (D E : Derivation ℤ A A) (h : Function.Commute D E)
    (S : Submonoid A) : Function.Commute (localDerivation D S) (localDerivation E S) := by
  let := localizedModule_isLocalization S
  let : Algebra.FormallyEtale A (LocalizedModule S A) :=
    Algebra.FormallyEtale.of_isLocalization S
  have he : ⁅localDerivation D S, localDerivation E S⁆ = 0 := by
    apply etale_derivation_ext (A := A) (LocalizedModule S A)
    intro a
    simp only [Derivation.commutator_apply, localDerivation_algebraMap, Derivation.zero_apply,
      h a, sub_self]
  exact fun a => sub_eq_zero.mp (Derivation.congr_fun he a)

/-- Commuting derivations give commuting derivations on every open. -/
theorem sectionDerivation_commute (D E : Derivation ℤ A A) (h : Function.Commute D E)
    (U : Opens (PrimeSpectrum.Top A)) : Function.Commute (sectionDerivation D U)
      (sectionDerivation E U) :=
  fun f => Subtype.ext <| funext fun x => localDerivation_commute D E h (denominators x.1) (f.1 x)

section Base
variable {K : Type*} [CommRing K] [Algebra K A]

/-- The base-ring action on sections is induced by constant regular functions. -/
scoped instance (priority := 90) sectionsAlgebra (U : Opens (PrimeSpectrum.Top A)) :
    Algebra K (Sections U) :=
  ((algebraMap A (Sections U)).comp (algebraMap K A)).toAlgebra

/-- The base-ring action on the local fraction model of a stalk. -/
scoped instance (priority := 90) localAlgebra (S : Submonoid A) :
    Algebra K (LocalizedModule S A) :=
  ((algebraMap A (LocalizedModule S A)).comp (algebraMap K A)).toAlgebra

/-- An absolute derivation killing the image of the base is base-linear. -/
private def overBase {T : Type*} [CommRing T] [Algebra K T] (d : Derivation ℤ T T)
    (h : ∀ a : K, d (algebraMap K T a) = 0) : Derivation K T T :=
  Derivation.mk' {
    toFun := d
    map_add' := d.map_add
    map_smul' := fun a b => by
      simp only [Algebra.smul_def, d.leibniz, h, mul_zero, add_zero, RingHom.id_apply]
      rfl }
    d.leibniz

/-- A base-linear derivation extended to a local ring. -/
def localDerivationOver (D : Derivation K A A) (S : Submonoid A) :
    Derivation K (LocalizedModule S A) (LocalizedModule S A) :=
  overBase (localDerivation (D.restrictScalars ℤ) S) fun a => by
    change localDerivation _ S (algebraMap A _ (algebraMap K A a)) = 0
    rw [localDerivation_algebraMap]
    exact (congrArg (algebraMap A _) (D.map_algebraMap a)).trans (map_zero _)

/-- A base-linear derivation acts on regular sections on any open. -/
def sectionDerivationOver (D : Derivation K A A) (U : Opens (PrimeSpectrum.Top A)) :
    Derivation K (Sections U) (Sections U) :=
  overBase (sectionDerivation (D.restrictScalars ℤ) U) fun a => by
    change sectionDerivation _ U (algebraMap A _ (algebraMap K A a)) = 0
    rw [sectionDerivation_algebraMap]
    exact (congrArg (algebraMap A _) (D.map_algebraMap a)).trans (map_zero _)

@[simp] theorem localDerivationOver_algebraMap (D : Derivation K A A) (S : Submonoid A) (a : A) :
    localDerivationOver D S (algebraMap A _ a) = algebraMap A _ (D a) :=
  localDerivation_algebraMap (D.restrictScalars ℤ) S a

@[simp] theorem sectionDerivationOver_algebraMap (D : Derivation K A A)
    (U : Opens (PrimeSpectrum.Top A)) (a : A) :
    sectionDerivationOver D U (algebraMap A _ a) = algebraMap A _ (D a) :=
  sectionDerivation_algebraMap (D.restrictScalars ℤ) U a

theorem sectionDerivationOver_res (D : Derivation K A A) {U V : Opens (PrimeSpectrum.Top A)}
    (i : V ⟶ U) (f : Sections U) :
    (Spec.structureSheaf A).obj.map i.op (sectionDerivationOver D U f) =
      sectionDerivationOver D V ((Spec.structureSheaf A).obj.map i.op f) := rfl

theorem sectionDerivationOver_commute (D E : Derivation K A A) (h : Function.Commute D E)
    (U : Opens (PrimeSpectrum.Top A)) : Function.Commute (sectionDerivationOver D U)
      (sectionDerivationOver E U) :=
  sectionDerivation_commute (D.restrictScalars ℤ) (E.restrictScalars ℤ) h U

/-- Evaluation at a prime commutes with differentiation. -/
theorem sectionDerivationOver_apply (D : Derivation K A A) (U : Opens (PrimeSpectrum.Top A))
    (f : Sections U) (x : U) :
    (sectionDerivationOver D U f).1 x = localDerivationOver D (denominators x.1) (f.1 x) := rfl

end Base
end
end BinomialPowerSums.AffineRegular
