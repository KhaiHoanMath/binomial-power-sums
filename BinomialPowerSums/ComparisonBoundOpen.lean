import BinomialPowerSums.ComparisonBoundPunctured

/-!
# Principal opens of the affine line

Here the ring is the literal localization at the product of the
linear factors. Empty lists of poles are included.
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


open MvPolynomial AlgebraicGeometry
variable [Fintype I] (a : I → K)

def denominator : MvPolynomial Unit K :=
  ∏ i, (X () - C (a i))

abbrev OpenRing := CoordinateRing (denominator a)

theorem open_smooth : Smooth (structureMap (OpenRing a)) := by
  let P := MvPolynomial Unit K
  let : Algebra.Smooth K P := {}
  let : Algebra.Smooth P (OpenRing a) := Algebra.Smooth.of_isLocalization_Away (denominator a)
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.comp K P (OpenRing a)))

theorem line_of_open (ha : Function.Injective a) :
    ∃ y : I → OpenRing a, Line a (coordinate (denominator a) ()) y := by
  let f := denominator a
  let P := MvPolynomial Unit K
  let R := OpenRing a
  let ι := algebraMap P R
  let x := coordinate f ()
  have h (i : I) : IsUnit (ι (X () - C (a i))) := by
    apply isUnit_of_dvd_unit _ (IsLocalization.Away.algebraMap_isUnit f (S:=R))
    exact map_dvd ι (Finset.dvd_prod_of_mem (fun j => X () - C (a j)) (Finset.mem_univ i))
  choose y hy using fun i => isUnit_iff_exists_inv'.mp (h i)
  refine ⟨y,ha,fun i => ?_,?_⟩
  · have hi := hy i
    change y i * algebraMap (MvPolynomial Unit K) R (X () - C (a i)) = 1 at hi
    rw [map_sub,← MvPolynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply] at hi
    exact hi
  let S := Algebra.adjoin K (Set.range (generators x y))
  have hm (p : MvPolynomial Unit K) : ι p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap (MvPolynomial Unit K) R (C c) ∈ S
      rw [← MvPolynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact S.mul_mem hp (Algebra.subset_adjoin ⟨none,rfl⟩)
  have hi : ι f * ∏ i, y i = 1 := by
    unfold f denominator
    rw [map_prod,← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (mul_comm _ _).trans (hy i)
  apply top_unique
  intro z _
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj f z
  have hy' : ∏ i, y i ∈ S := S.prod_mem fun i _ => Algebra.subset_adjoin ⟨some i,rfl⟩
  have hz : ι p * (∏ i, y i)^n = z := by
    change z * ι f ^ n = ι p at hp
    rw [← hp,mul_assoc,← mul_pow,hi,one_pow,mul_one]
  rw [← hz]
  exact S.mul_mem (hm p) (S.pow_mem hy' _)

theorem open_pole_bound (ha : Function.Injective a) (k : ℕ) : PoleBound (OpenRing a) k := by
  obtain ⟨_,h⟩ := line_of_open a ha
  exact h.pole_bound k

end PartialFractions

end
end BinomialPowerSums.AffineComparison
