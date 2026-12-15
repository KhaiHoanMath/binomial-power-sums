import BinomialPowerSums.ComparisonBoundValues

/-!
# A degree-independent denominator bound for moving punctures

Every differential form of positive degree on a line with rational
punctures has integral periods at sufficiently large primes for the
chosen finite set of generators and functional. No factor of p is
needed. In particular all the bounds required for the arithmetic
obstruction hold.
-/

namespace BinomialPowerSums.AffineComparison

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius Filter
open CategoryTheory
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] baseAlgebra HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace PartialFractions

variable {A : Type} [CommRing A] [Algebra K A] {I : Type}


variable [Finite I] {a : I → K} {x : A} {y : I → A} (h : Line a x y)
include h

theorem Line.uniform_all {P : ℕ → ℕ} (hp : Primes P) (k : ℕ)
    (f : Module.Dual K (H A k)) (s : Finset A) :
    ∀ᶠ n in atTop, ∀ m, ∀ u : cycles A k, u.val ∈ formsAt s m (k+1) →
      Good (P n) (baseMap (f (classOf A k u))) := by
  cases k with
  | zero => exact h.uniform hp f s
  | succ k =>
    filter_upwards with n m u hu
    have hz : u.val = 0 := by
      have hs : formsAt s m (k+2) ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨c,v,_,_,rfl⟩
        rw [h.higher,smul_zero]
        exact Submodule.zero_mem _
      exact (Submodule.mem_bot ℤ).mp (hs hu)
    have : Fact (P n).Prime := ⟨hp.prime n⟩
    rw [show u = 0 from Subtype.ext hz,map_zero,map_zero]
    exact good_zero

theorem Line.pole_bound (k : ℕ) : PoleBound A k := by
  intro f s c N
  choose P hP hp using Nat.exists_infinite_primes
  have hpr : Primes P := ⟨hp,tendsto_atTop_mono hP tendsto_id⟩
  obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop N).and (h.uniform_all hpr k f s)).exists
  refine ⟨P n,hn.trans (hP n),hp n,fun u he => ?_⟩
  have : Fact (P n).Prime := ⟨hp n⟩
  rw [map_nsmul,← natCast_zsmul]
  exact good_int_multiple (hu _ u he) _

theorem Line.no_growth {k q : ℕ} (hq : 0 < q) : ¬ PoleGrowth A k q := by
  rintro ⟨f,s,c,hg⟩
  choose P hP hp using Nat.exists_infinite_primes
  have hpr : Primes P := ⟨hp,tendsto_atTop_mono hP tendsto_id⟩
  obtain ⟨n,hn,hu⟩ := ((hpr.tends.eventually hg).and (h.uniform_all hpr k f s)).exists
  obtain ⟨u,he,hbad⟩ := hn (hp n) 0 hq
  rw [pow_zero,one_smul] at hbad
  exact hbad (hu _ u he)

end PartialFractions

end
end BinomialPowerSums.AffineComparison
