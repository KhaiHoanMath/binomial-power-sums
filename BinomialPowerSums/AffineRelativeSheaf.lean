import BinomialPowerSums.AffineRegularDerivation
import BinomialPowerSums.RelativeCoordinateComplex
import Mathlib.RingTheory.LocalProperties.Basic

/-! # Sheaves of relative forms in a coordinate frame

On an affine spectrum, a relative form is a tuple of regular coefficients.
For each wedge tangent to a pair of faces, its coefficient belongs to the
face ideal at every prime. This condition is local. The differential acts
on the structure sheaf and preserves the face condition stalkwise.
-/

namespace BinomialPowerSums.AffineRegular

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite TopCat
open RelativeTopDeRham

noncomputable section

universe u
variable {A : Type u} [CommRing A] {d c k : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- A stalk of regular functions in the local fraction description of the structure sheaf. -/
abbrev LocalRingAt (x : PrimeSpectrum.Top A) := LocalizedModule (denominators x) A

/-- Evaluation of regular sections in the local ring at a point of the open set. -/
def valueAt {U : Opens (PrimeSpectrum.Top A)} (p : U) : Sections U →+* LocalRingAt p.1 where
  toFun f := f.1 p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Regularity is checked coefficientwise. Vanishing of a tangential
coefficient on the faces is ideal membership in each local ring. -/
def relativeFormPredicate (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ) :
    LocalPredicate (fun p : PrimeSpectrum.Top A => CoordinateForm d k (LocalRingAt p)) where
  pred {U} w :=
    (∀ s, (StructureSheaf.isLocallyFraction A A).pred (fun p : U => w p s)) ∧
    (∀ (p : U) (s : Fin k ↪o Fin d) (j : Fin c), (∀ i, s i ≠ normal j) →
      algebraMap A (LocalRingAt p.1) (x j * (1 - x j)) ∣ w p s)
  res i w h := ⟨fun s => (StructureSheaf.isLocallyFraction A A).res i _ (h.1 s),
    fun p s j hm => h.2 (i p) s j hm⟩
  locality {U} w hw := by
    constructor
    · intro s
      apply (StructureSheaf.isLocallyFraction A A).locality
      intro p
      obtain ⟨V, hp, i, h⟩ := hw p
      exact ⟨V, hp, i, h.1 s⟩
    · intro p s j hm
      obtain ⟨V, hp, i, h⟩ := hw p
      exact h.2 ⟨p.1, hp⟩ s j hm

/-- Sheaf of relative coordinate forms as regular functions with pointwise face conditions. -/
def relativeFormSheaf (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ) :
    Sheaf (Type u) (PrimeSpectrum.Top A) :=
  subsheafToTypes (relativeFormPredicate normal x k)

abbrev RelativeSections (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ)
    (U : Opens (PrimeSpectrum.Top A)) :=
  (relativeFormSheaf normal x k).obj.obj (op U)

/-- A coefficient of a relative form is a section of the structure sheaf. -/
def coefficient {normal : Fin c → Fin d} {x : Fin c → A} {U : Opens (PrimeSpectrum.Top A)}
    (w : RelativeSections normal x k U) (s : Fin k ↪o Fin d) : Sections U :=
  ⟨fun p => w.1 p s, w.2.1 s⟩

section Differential
variable {K : Type*} [Field K] [Algebra K A]

/-- Exterior differentiation in a frame commutes with a ring map intertwining the partials. -/
theorem coordinateD_map {T : Type*} [CommRing T] [Algebra K T] (φ : A →+* T)
    (D : Fin d → Derivation K A A) (E : Fin d → Derivation K T T)
    (h : ∀ i a, φ (D i a) = E i (φ a)) (w : CoordinateForm d k A)
    (s : Fin (k+1) ↪o Fin d) :
    φ (coordinateD D w s) = coordinateD E (fun j => φ (w j)) s := by
  change φ (∑ i : Fin (k+1), (-1:ℤ)^i.val • _) = ∑ i : Fin (k+1), (-1:ℤ)^i.val • _
  simp only [map_sum, map_zsmul, h]

/-- Exterior derivative of relative forms on an arbitrary open of the spectrum. -/
def relativeSectionD (D : Fin d → Derivation K A A) (normal : Fin c → Fin d) (x : Fin c → A)
    (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) {U : Opens (PrimeSpectrum.Top A)}
    (w : RelativeSections normal x k U) : RelativeSections normal x (k+1) U := by
  let v := coordinateD (fun i => sectionDerivationOver (D i) U) (coefficient w)
  refine ⟨fun p s => valueAt p (v s), fun s => (v s).2, ?_⟩
  intro p s j hm
  let δ := fun i => localDerivationOver (D i) (denominators p.1)
  let y := fun j => algebraMap A (LocalRingAt p.1) (x j)
  have ht' (i j) (h : i ≠ normal j) : δ i (y j) = 0 := by
    simp only [δ, y, localDerivationOver_algebraMap, ht i j h, map_zero]
  have hw : (fun t => w.1 p t) ∈ relativeCoordinateForms K normal y k := by
    intro t j ht
    simpa only [y, map_mul, map_sub, map_one] using w.2.2 p t j ht
  have hv := coordinateD_relative δ normal y ht' hw s j hm
  have he := coordinateD_map (valueAt p) (fun i => sectionDerivationOver (D i) U) δ
    (fun i a => sectionDerivationOver_apply (D i) U a p) (coefficient w) s
  apply (congrArg (fun a => algebraMap A (LocalRingAt p.1) (x j * (1 - x j)) ∣ a) he).mpr
  rw [map_mul, map_sub, map_one]
  exact hv

/-- The coefficients of the sectionwise differential are the exterior
derivatives of the coefficient arrays in the structure sheaf. -/
theorem coefficient_relativeSectionD (D : Fin d → Derivation K A A) (normal : Fin c → Fin d)
    (x : Fin c → A) (ht : ∀ i j, i ≠ normal j → D i (x j) = 0) {U : Opens (PrimeSpectrum.Top A)}
    (w : RelativeSections normal x k U) (s : Fin (k+1) ↪o Fin d) :
    coefficient (relativeSectionD D normal x ht w) s =
      coordinateD (fun i => sectionDerivationOver (D i) U) (coefficient w) s := rfl

/-- Construct a global relative section from its coefficients in the affine algebra. -/
def toGlobal (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ)
    (w : relativeCoordinateForms K normal x k) : RelativeSections normal x k ⊤ :=
  ⟨fun p s => algebraMap A (LocalRingAt p.1) (w.1 s),
   fun s => (algebraMap A (Sections ⊤) (w.1 s)).2,
   fun p s j hm => map_dvd (algebraMap A (LocalRingAt p.1)) (w.2 s j hm)⟩

private theorem dvd_of_local (a b : A) (h : ∀ p : PrimeSpectrum A,
    algebraMap A (LocalRingAt p) a ∣ algebraMap A (LocalRingAt p) b) : a ∣ b := by
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let := hP.isPrime
  let p : PrimeSpectrum A := ⟨P, inferInstance⟩
  let := localizedModule_isLocalization P.primeCompl
  let e := IsLocalization.algEquiv P.primeCompl (LocalRingAt p) (Localization.AtPrime P)
  have hp := map_dvd e (h p)
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact (by simpa only [e.commutes] using hp)

/-- The affine comparison. The inverse descends each global regular coefficient
to the coordinate ring, then tests membership in each face ideal at maximal ideals. -/
def globalEquiv (normal : Fin c → Fin d) (x : Fin c → A) (k : ℕ) :
    relativeCoordinateForms K normal x k ≃ RelativeSections normal x k ⊤ :=
  Equiv.ofBijective (toGlobal normal x k) <| by
    have hab : Function.Bijective (algebraMap A (Sections ⊤)) :=
      StructureSheaf.algebraMap_obj_top_bijective
    constructor
    · intro w v h
      apply Subtype.ext
      funext s
      exact hab.1 (congrArg (fun f => coefficient f s) h)
    · intro w
      choose a ha using fun s => hab.2 (coefficient w s)
      have hw : a ∈ relativeCoordinateForms K normal x k := by
        intro s j hm
        apply dvd_of_local
        intro p
        let q : (⊤ : Opens (PrimeSpectrum.Top A)) := ⟨p, trivial⟩
        have he := congrArg (valueAt q) (ha s)
        exact he.symm ▸ w.2.2 q s j hm
      exact ⟨⟨a, hw⟩, Subtype.ext <| funext fun p => funext fun s => congrArg (valueAt p) (ha s)⟩

/-- The affine comparison intertwines the two differentials in every degree. -/
theorem globalEquiv_differential (D : Fin d → Derivation K A A) (normal : Fin c → Fin d)
    (x : Fin c → A) (ht : ∀ i j, i ≠ normal j → D i (x j) = 0)
    (w : relativeCoordinateForms K normal x k) :
    globalEquiv normal x (k+1) (relativeCoordinateD D normal x ht k w) =
      relativeSectionD D normal x ht (globalEquiv normal x k w) := by
  apply Subtype.ext
  funext p s
  exact congrArg (valueAt p) (coordinateD_map (algebraMap A (Sections ⊤)) D
    (fun i => sectionDerivationOver (D i) ⊤)
    (fun i a => (sectionDerivationOver_algebraMap (D i) ⊤ a).symm) w.1 s)

end Differential
end
end BinomialPowerSums.AffineRegular
