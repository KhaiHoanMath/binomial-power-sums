import BinomialPowerSums.GeometricDegreeOne

/-! # Curvature on a two-chart Čech–de Rham group

This is a characteristic-p calculation on the actual cohomology quotient
and the Lie connection of two affine curve charts. The first curvature
can be represented by a function on the overlap with zero differential.
The second curvature kills that representative.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

open KaehlerLie KaehlerDifferential TwoChartCartan
open scoped KaehlerDifferential

variable {p : ℕ} {K A B : Type} [Field K] [Differential K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

private theorem naturality {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (f : V →+ W) (T : V →+ V) (U : W →+ W) (h : Function.Semiconj f T U) (p : ℕ) :
    Function.Semiconj f (curvature T p) (curvature U p) := by
  intro x
  rw [curvature_apply,curvature_apply,map_sub,h x,h.iterate_right p x]

namespace Restricted

variable (h : Restricted K p)
  (l r : A →ₐ[K] B) (P Q : Lift K A) (O : Lift K B)
  (hl : ∀ a, l (P.P a) = O.P (l a)) (u : Ω[A⁄K]) (hu : Submodule.span A {u} = ⊤)

local notation "T" => cechLifts l r P Q O hl u hu

include h in
theorem cech_exact (z : C₁ K A B) (hz : coboundary l r z = 0) :
    ∃ v, boundary l r v = (curvature (T).degreeOne.deriv p)^[2] z := by
  let ψ := curvature (T).degreeOne.deriv p
  let x := (h.contract P z.1,h.contract Q z.2.1)
  have hL : (ψ z).1 = D K A x.1 := by
    let f := AddMonoidHom.fst Ω[A⁄K] (Ω[A⁄K] × B)
    exact (naturality f (T).degreeOne.deriv P.lie (fun _ => rfl) p z).trans
      (h.lie_exact P u hu _)
  have hR : (ψ z).2.1 = D K A x.2 := by
    let f := (AddMonoidHom.fst Ω[A⁄K] B).comp (AddMonoidHom.snd Ω[A⁄K] (Ω[A⁄K] × B))
    exact (naturality f (T).degreeOne.deriv Q.lie (fun _ => rfl) p z).trans
      (h.lie_exact Q u hu _)
  let y := (ψ z).2.2 - (boundary l r x).2.2
  let ι : B →+ C₁ K A B :=
    { toFun := fun a => (0,0,a)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm rfl) }
  have he : ψ z - boundary l r x = ι y :=
    Prod.ext (sub_eq_zero.mpr hL) (Prod.ext (sub_eq_zero.mpr hR) rfl)
  have hy : D K B y = 0 := by
    have hc : coboundary l r (ψ z) = 0 := by
      have hs := naturality (coboundary l r).toAddMonoidHom (T).degreeOne.deriv
        O.lie (T).coboundary_horizontal p z
      change coboundary l r (ψ z) = curvature O.lie p (coboundary l r z) at hs
      rw [hs,hz,map_zero]
    have ht : coboundary l r (ι y) = 0 := by
      rw [← he,map_sub,hc,coboundary_boundary,sub_zero]
    change TwoChartCartan.pull r 0 - TwoChartCartan.pull l 0 - D K B y = 0 at ht
    simpa using ht
  have hkill : ψ (ι y) = 0 := by
    have hι : Function.Semiconj ι O.functions.deriv (T).degreeOne.deriv := by
      intro b
      change (0,0,O.functions.deriv b) = (P.lie 0,Q.lie 0,
        O.functions.deriv b + (T).contraction 0)
      rw [map_zero,map_zero,map_zero,add_zero]
    show curvature (T).degreeOne.deriv p (ι y) = 0
    rw [← naturality ι _ _ hι p y,← h.contract_D O,hy,map_zero,map_zero]
  have hb := naturality (boundary l r).toAddMonoidHom (T).degreeZero.deriv
    (T).degreeOne.deriv (T).boundary_horizontal p x
  refine ⟨curvature (T).degreeZero.deriv p x,?_⟩
  change boundary l r _ = ψ (ψ z)
  change boundary l r _ = ψ (boundary l r x) at hb
  rw [hb]
  rw [← he,map_sub,sub_eq_zero] at hkill
  exact hkill.symm

include h in
/-- The Euler p-curvature squares to zero on the two-chart group. -/
theorem cech_square (v : H₁ l r) :
    (curvature (T).connection.deriv p)^[2] v = 0 := by
  let Z := LinearMap.ker (coboundary l r)
  let W := boundariesInCycles (boundary l r) (coboundary l r)
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective W v
  let U := ((T).degreeOne.restrict Z (T).coboundary_horizontal.ker_stable).deriv
  have hq := naturality W.mkQ.toAddMonoidHom U (T).connection.deriv (fun _ => rfl) p
  have hs := naturality Z.subtype.toAddMonoidHom U (T).degreeOne.deriv (fun _ => rfl) p
  change (curvature (T).connection.deriv p)^[2] (W.mkQ.toAddMonoidHom z) = 0
  rw [← hq.iterate_right 2 z]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨v,hv⟩ := h.cech_exact l r P Q O hl u hu z z.prop
  exact ⟨v,hv.trans (hs.iterate_right 2 z).symm⟩

end Restricted

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
