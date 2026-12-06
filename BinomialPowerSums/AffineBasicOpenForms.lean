import BinomialPowerSums.AffineRelativeSheafComplex
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Relative forms on a distinguished open

A regular coefficient on a distinguished open belongs to a principal ideal
exactly when it belongs to the corresponding ideal in every local ring.
For the relative complex, this characterizes its actual sheaf sections by
divisibility in the ring of sections.
-/

namespace BinomialPowerSums.AffineRegular

open AlgebraicGeometry TopologicalSpace CategoryTheory
open RelativeTopDeRham

noncomputable section
universe u
variable {A : Type u} [CommRing A]
set_option backward.isDefEq.respectTransparency false

/-- Divisibility of any two sections on a distinguished open can be tested in
the local rings of its points. No regularity assumption on the divisor is needed. -/
theorem basicOpen_dvd_iff (f : A) (a z : Sections (PrimeSpectrum.basicOpen f)) :
    a ∣ z ↔ ∀ p : PrimeSpectrum.basicOpen f, valueAt p a ∣ valueAt p z := by
  refine ⟨fun h p => map_dvd (valueAt p) h, fun h => ?_⟩
  let S := Sections (PrimeSpectrum.basicOpen f)
  let : IsLocalization.Away f S := StructureSheaf.IsLocalization.to_basicOpen A f
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let : P.IsPrime := hP.isPrime
  let T := Localization.AtPrime P
  let q : PrimeSpectrum A := ⟨P.comap (algebraMap A S), inferInstance⟩
  have hf : q ∈ PrimeSpectrum.basicOpen f :=
    P.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit f)
  let p : PrimeSpectrum.basicOpen f := ⟨q, hf⟩
  let := localizedModule_isLocalization (denominators q)
  let : IsLocalization.AtPrime T q.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers f) T P
  let e := IsLocalization.algEquiv (denominators q) (LocalRingAt p.1) T
  have he : e.toRingHom.comp (valueAt p) = algebraMap S T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext v
    exact (e.commutes v).trans (IsScalarTower.algebraMap_apply A S T v)
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  rw [← he]
  exact map_dvd e (h p)

/-- On each distinguished open the stalkwise face condition is exactly the
ordinary coefficient divisibility condition in its own ring of regular functions. -/
theorem mem_sectionModule_basicOpen_iff {K : Type u} [Field K] [Algebra K A] {c d k : ℕ}
    (f : A) (normal : Fin c → Fin d) (x : Fin c → A)
    (w : CoordinateForm d k (Sections (PrimeSpectrum.basicOpen f))) :
    w ∈ sectionModule K normal x k (PrimeSpectrum.basicOpen f) ↔
      w ∈ relativeCoordinateForms K normal (fun j => algebraMap A _ (x j)) k := by
  constructor
  · intro h s j hm
    apply (basicOpen_dvd_iff f _ _).mpr
    intro p
    exact h p s j hm
  · intro h p s j hm
    exact (basicOpen_dvd_iff f _ _).mp (h s j hm) p

end
end BinomialPowerSums.AffineRegular
