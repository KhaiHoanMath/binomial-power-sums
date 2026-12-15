import BinomialPowerSums.ComparisonPositiveDescent
import BinomialPowerSums.ComparisonPositivePole

/-! # A finite image criterion on logarithmic cocycles

A fixed finitely generated module over a fixed finite type subring
of ℚ(z) has good Laurent coefficients outside finitely many primes
after any fixed linear observation. At p one can also divide by
arbitrary integers prime to p.
-/

namespace BinomialPowerSums.AffineComparison.Logarithmic

open ProductLogResidue ProductLogResidue.Laurent
noncomputable section
local notation "QK" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra
open Filter AlgebraicGeometry CategoryTheory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard rationalParameter baseAlgebra

variable {p k : ℕ} {A : Type} [CommRing A] [Algebra QK A]

private theorem cancel_multiple [Fact p.Prime] {a : QK} {m : ℕ} (hm : ¬ p ∣ m)
    (ha : Good p (baseMap (m • a))) : Good p (baseMap a) := by
  intro i
  obtain ⟨q,hq,hq'⟩ := ha i
  have hne : (m : ℂ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 from fun h => hm (h ▸ dvd_zero _))
  rw [map_nsmul,HahnSeries.coeff_smul,nsmul_eq_mul] at hq
  refine ⟨q/m,?_,?_⟩
  · rw [Rat.cast_div,Rat.cast_natCast,← hq,mul_div_cancel_left₀ _ hne]
  · rw [padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr hm,div_one]
    exact hq'

variable {W : Type} [AddCommGroup W] [Module QK W]

/-- The p-local span of a fixed finite set over a finite type ring. -/
def LocalSpan (s : Finset QK) (u : Finset W) (p : ℕ) (x : W) : Prop :=
  ∃ m : ℕ, ¬ p ∣ m ∧ ∃ a : W → QK, (∀ w ∈ u, a w ∈ Algebra.adjoin ℤ (s : Set QK)) ∧
    m • x = ∑ w ∈ u, a w • w

theorem LocalSpan.good (s : Finset QK) (u : Finset W) (f : W →ₗ[QK] QK)
    {P : ℕ → ℕ} (hp : Primes P) :
    ∀ᶠ i in atTop, ∀ x : W, LocalSpan s u (P i) x → Good (P i) (baseMap (f x)) := by
  have ht : ∀ᶠ i in atTop, ∀ w ∈ u, Good (P i) (baseMap (f w)) :=
    (eventually_all_finset u).mpr fun w _ => hp.rational _
  filter_upwards [ht,hp.adjoin s] with i hi hs x hx
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  obtain ⟨m,hm,a,ha,he⟩ := hx
  apply cancel_multiple hm
  rw [← map_nsmul,he,map_sum,map_sum]
  intro j
  rw [HahnSeries.coeff_sum]
  apply Integral.sum
  intro w hw
  rw [map_smul,smul_eq_mul,map_mul]
  exact ((hs _ (ha w hw)).mul (hi w hw)) j

end
end BinomialPowerSums.AffineComparison.Logarithmic
