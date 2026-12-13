import BinomialPowerSums.MiddleConstituent

/-! # Transferring a period through restriction

A horizontal period is given on representatives of affine classes
and vanishes on the representatives of zero. It suffices to lift the
single class of interest to the proper model. The functional need not
be defined on every class there.
-/

namespace BinomialPowerSums.MiddleDescent
open PeriodSubquotient RelativePeriodAlgebra CentralBinomialGeometry DifferentialBound
noncomputable section
attribute [local instance] rationalParameter
attribute [local instance 2500] algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
local notation "K" => RatFunc ℚ

theorem realization_of_lift
    {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    {D : Connection K U} {E : Connection K V} {F : Connection K W}
    (r : U →ₗ[K] W) (hr : D.Horizontal F r)
    (f : V →ₗ[K] W) (hf : E.Horizontal F f)
    (g : V →ₗ[K] Expansion) (hg : E.Horizontal expansionConnection g)
    (hk : LinearMap.ker f ≤ LinearMap.ker g)
    (v : V) (hv : ∃ x, r x = f v)
    {s : PowerSeries ℚ} (hs : g v = HahnSeries.ofPowerSeries ℤ ℚ s)
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n s} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M s)
    (hl : M (Fin.last μ) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D := by
  let e := f.quotKerEquivRange
  let q := ((LinearMap.ker f).liftQ g hk).comp e.symm.toLinearMap
  have fac (y : V) : q (f.rangeRestrict y) = g y := by
    change ((LinearMap.ker f).liftQ g hk) (e.symm (e (Submodule.Quotient.mk y))) = _
    rw [e.symm_apply_apply, Submodule.liftQ_apply]
  have hq : (F.restrict f.range hf.range_stable).Horizontal expansionConnection q := by
    intro y
    obtain ⟨a,rfl⟩ := f.surjective_rangeRestrict y
    have he : (F.restrict _ hf.range_stable).deriv (f.rangeRestrict a) =
        f.rangeRestrict (E.deriv a) := Subtype.ext (hf a).symm
    rw [he, fac, fac, hg]
  let S := f.range.comap r
  have hS : D.Stable S := hr.comap_stable hf.range_stable
  let R := (r.comp S.subtype).codRestrict f.range fun y => y.property
  have hR : (D.restrict S hS).Horizontal (F.restrict f.range hf.range_stable) R :=
    fun y => Subtype.ext (hr y.val)
  have hp : (D.restrict S hS).Horizontal expansionConnection (q.comp R) :=
    fun y => (congrArg q (hR y)).trans (hq (R y))
  obtain ⟨x,hx⟩ := hv
  let z : S := ⟨x,v,hx.symm⟩
  have hz : R z = f.rangeRestrict v := Subtype.ext hx
  have hv' : q.comp R z = HahnSeries.ofPowerSeries ℤ ℚ s :=
    (congrArg q hz).trans ((fac v).trans hs)
  exact (minimal_module_of_period hμ hM hl _ hp z hv').trans
    ⟨S,hS,LinearMap.id,fun _ => rfl,Function.surjective_id⟩

end
end BinomialPowerSums.MiddleDescent
