import BinomialPowerSums.DivisorialLogEquations
import Mathlib.RingTheory.Localization.Ideal

/-! # Divisorial weights after restricting a prime boundary chart

On a smaller affine localization, a prime boundary equation either survives
as a prime or becomes a unit. The latter case contributes only regular
forms. Hence the original finite list continues to compute all intrinsic
weights without changing the indexing set.
-/
namespace BinomialPowerSums.LogBoundary
noncomputable section
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
variable (M : Submonoid A) [hloc : IsLocalization M S]
include M hloc

/-- A non-zero-divisor remains a non-zero-divisor after any localization. -/
theorem isLeftRegular_localization {a : A} (hr : IsLeftRegular a) :
    IsLeftRegular (algebraMap A S a) := by
  apply isLeftRegular_iff_isRegular.mpr
  apply isRegular_iff_mem_nonZeroDivisors.mpr
  exact IsLocalization.map_nonZeroDivisors_le M S
    ⟨a,isRegular_iff_mem_nonZeroDivisors.mp (isLeftRegular_iff_isRegular.mp hr),rfl⟩

/-- A prime non-zero-divisor either cuts out a prime divisor on the smaller
chart or has empty zero locus there. -/
theorem prime_or_isUnit_localization {a : A} (ha : Prime a) (hr : IsLeftRegular a) :
    Prime (algebraMap A S a) ∨ IsUnit (algebraMap A S a) := by
  rcases subsingleton_or_nontrivial S with hs | hs
  · exact Or.inr (isUnit_of_subsingleton _)
  by_cases hu : IsUnit (algebraMap A S a)
  · exact Or.inr hu
  apply Or.inl
  apply (Ideal.span_singleton_prime (isLeftRegular_localization M hr).ne_zero).mp
  let I := Ideal.span ({a} : Set A)
  have hI : I.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have hd : Disjoint (M : Set A) (I : Set A) := by
    apply Set.disjoint_left.mpr
    intro s hM hI
    have h : a ∣ s := Ideal.mem_span_singleton.mp hI
    exact hu (isUnit_of_dvd_unit (map_dvd (algebraMap A S) h) (IsLocalization.map_units S ⟨s,hM⟩))
  simpa only [I, Ideal.map_span, Set.image_singleton] using
    (IsLocalization.isPrime_of_isPrime_disjoint M S I hI hd)

variable {K L I : Type*} [CommRing K] [CommRing L] [Fintype I]
  [Algebra K S] [Algebra S L] [Algebra K L] [IsScalarTower K S L]

/-- On every smaller localization, the intrinsic divisorial filtration is
computed with the original indexed equations, including equations now
invertible on the whole smaller chart. -/
theorem divisorialWeight_on_localized_chart (t : I → A) (ht : ∀ i, Prime (t i))
    (hr : ∀ i, IsLeftRegular (t i))
    [IsLocalization.Away (∏ i, algebraMap A S (t i)) L] (n w : ℕ) :
    weight (K := K) (A := S) (divisorialUnit (A := S) (S := L)) n w =
      weight (equationUnit (S := L) (fun i ↦ algebraMap A S (t i))) n w :=
  divisorialWeight_eq_primeEquations_of_regular_prime_or_unit _ (fun i ↦ prime_or_isUnit_localization M (ht i) (hr i))
    (fun i ↦ isLeftRegular_localization M (hr i)) n w

end
end BinomialPowerSums.LogBoundary
