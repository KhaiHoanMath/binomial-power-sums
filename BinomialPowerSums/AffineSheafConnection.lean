import BinomialPowerSums.AffineRelativeSheafComplex

/-! # The parameter connection on the affine sheaf complex

A lift of the base derivation which fixes the face coordinates acts on the
relative forms on every open. The action respects restriction and commutes
with the exterior derivative whenever the parameter and spatial derivatives
commute on the coordinate ring.
-/

namespace BinomialPowerSums.AffineRegular

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open RelativeTopDeRham RelativePeriodAlgebra PeriodSubquotient
open scoped Differential

noncomputable section
universe u
variable {A K : Type u} [CommRing A] [Field K] [Algebra K A] [Differential K] {d c k : ℕ}
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra

variable (P : Derivation ℤ A A) (normal : Fin c → Fin d) (x : Fin c → A)
  (hK : ∀ a : K, P (algebraMap K A a) = algebraMap K A a′)
  (hx : ∀ j, P (x j) = 0)

omit [Differential K] in
include hx in
private theorem parameter_mem (U : Opens (PrimeSpectrum.Top A)) (w : sectionModule K normal x k U) :
    (fun s => sectionDerivation P U (w.1 s)) ∈ sectionModule K normal x k U := by
  intro p s j ht
  obtain ⟨a, ha⟩ := w.2 p s j ht
  let L := LocalRingAt p.1
  let D := localDerivation P (denominators p.1)
  let v := algebraMap A L (x j)
  have hv : D v = 0 := by
    exact (localDerivation_algebraMap P (denominators p.1) (x j)).trans
      ((congrArg (algebraMap A L) (hx j)).trans (map_zero _))
  refine ⟨D a, ?_⟩
  change D (valueAt p (w.1 s)) = v * (1 - v) * D a
  change valueAt p (w.1 s) = v * (1 - v) * a at ha
  rw [ha]
  simp [D.leibniz, hv, smul_eq_mul]

include P hK hx in
/-- The induced connection on regular relative forms on one open of the chart. -/
def sectionConnection (k : ℕ) (U : Opens (PrimeSpectrum.Top A)) :
    Connection K (sectionModule K normal x k U) where
  deriv :=
    { toFun := fun w => ⟨_, parameter_mem P normal x hx U w⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun v w => Subtype.ext (funext fun s => map_add (sectionDerivation P U) (v.1 s) (w.1 s)) }
  leibniz a w := by
    apply Subtype.ext
    funext s
    change sectionDerivation P U (a • w.1 s) = a′ • w.1 s + a • sectionDerivation P U (w.1 s)
    simp only [Algebra.smul_def]
    change sectionDerivation P U (algebraMap A _ (algebraMap K A a) * _) =
      algebraMap A _ (algebraMap K A a′) * _ + _
    rw [Derivation.leibniz, sectionDerivation_algebraMap, hK a]
    simp only [smul_eq_mul]
    rw [show algebraMap K (Sections U) a = algebraMap A _ (algebraMap K A a) from rfl]
    ring

/-- Restriction maps are horizontal. -/
theorem sectionConnection_restrict (k : ℕ) {U V : Opens (PrimeSpectrum.Top A)} (i : V ⟶ U) :
    (sectionConnection P normal x hK hx k U).Horizontal (sectionConnection P normal x hK hx k V)
      (moduleRestriction normal x k i) :=
  fun w => Subtype.ext (funext fun s => sectionDerivation_res P i (w.1 s))

/-- If the spatial partials commute with the parameter derivative, the sheaf
differential is horizontal on every open. -/
theorem sectionConnection_differential (D : Fin d → Derivation K A A)
    (hPD : ∀ i, Function.Commute P (D i)) (ht : ∀ i j, i ≠ normal j → D i (x j) = 0)
    (k : ℕ) (U : Opens (PrimeSpectrum.Top A)) :
    (sectionConnection P normal x hK hx k U).Horizontal (sectionConnection P normal x hK hx (k+1) U)
      (moduleD D normal x ht k U) := by
  intro w
  apply Subtype.ext
  funext s
  symm
  change sectionDerivation P U (∑ j : Fin (k+1), (-1:ℤ)^j.val •
    sectionDerivationOver (D (s j)) U (w.1 (omitDirection s j))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  exact congrArg (fun y => (-1:ℤ)^j.val • y)
    (sectionDerivation_commute P ((D (s j)).restrictScalars ℤ) (hPD (s j)) U (w.1 (omitDirection s j)))

section Chart
variable {t c d : ℕ} (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)

/-- On the chart this is the connection induced by the parameter derivative
of its localized polynomial algebra. -/
def chartSectionConnection (k : ℕ) (U : Opens (PrimeSpectrum.Top (OpenRing B))) :=
  sectionConnection (parameterDerivative (polarPolynomial B)) (fun j : Fin c => e (.inr j))
    (fun j => RelativeTopDeRham.coordinate B (.inr j)) (parameter_algebraMap (polarPolynomial B))
    (fun j => parameter_coordinate (polarPolynomial B) (.inr j)) k U

/-- Global regular coefficients give a horizontal identification with the
affine coordinate connection in the paper's frame. -/
theorem chartGlobal_horizontal (k : ℕ) :
    (frameDegreeConnection B e k).Horizontal (chartSectionConnection B e k ⊤)
      (globalLinearEquiv (K := K) (fun j : Fin c => e (.inr j)) (fun j => RelativeTopDeRham.coordinate B (.inr j)) k).toLinearMap := by
  intro w
  apply Subtype.ext
  funext s
  exact (sectionDerivation_algebraMap (parameterDerivative (polarPolynomial B)) ⊤ (w.1 s)).symm

/-- The comparison in one degree in any chosen ordering of the coordinates. -/
abbrev chartGlobalEquiv (k : ℕ) :=
  globalLinearEquiv (K := K) (fun j : Fin c => e (.inr j))
    (fun j => RelativeTopDeRham.coordinate B (.inr j)) k

/-- The spatial differential on regular global sections in the chosen chart. -/
abbrev chartGlobalD (k : ℕ) :=
  moduleD (fun i => fiberDerivative (polarPolynomial B) (e.symm i))
    (fun j : Fin c => e (.inr j)) (fun j => RelativeTopDeRham.coordinate B (.inr j))
    (frame_tangent_coordinate B e) k ⊤

omit [Differential K] in
theorem chartGlobalEquiv_d (k : ℕ) (w : FrameForms B e k) :
    chartGlobalEquiv B e (k+1) (frameD B e k w) =
      chartGlobalD B e k (chartGlobalEquiv B e k w) :=
  congrArg (sectionModuleEquiv (K := K) _ _ (k+1) ⊤).symm
    (globalEquiv_differential _ _ _ (frame_tangent_coordinate B e) w)

/-- The connection on regular global sections preserves the last boundary subspace. -/
theorem chartGlobalD_horizontal (k : ℕ) :
    (chartSectionConnection B e k ⊤).Horizontal (chartSectionConnection B e (k+1) ⊤)
      (chartGlobalD B e k) :=
  sectionConnection_differential _ _ _ _ _ _ (fun i => parameter_fiber_commute _ (e.symm i))
    (frame_tangent_coordinate B e) k ⊤

variable {n : ℕ} (e' : Index t c ≃ Fin (n+1))

/-- The connection on the top cohomology of ordinary regular global sections. -/
def chartGlobalTopConnection :=
  (chartSectionConnection B e' (n+1) ⊤).quotient _ (chartGlobalD_horizontal B e' n).range_stable

omit [Differential K] in
/-- The global section comparison carries the affine last-boundary quotient
to the same quotient of regular global forms. -/
def chartGlobalTopEquiv :
    (FrameForms B e' (n+1) ⧸ LinearMap.range (frameD B e' n)) ≃ₗ[K]
      (_ ⧸ LinearMap.range (chartGlobalD B e' n)) := by
  apply Submodule.Quotient.equiv _ _ (chartGlobalEquiv B e' (n+1))
  ext v
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, (chartGlobalEquiv_d B e' n w).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (chartGlobalEquiv B e' n).surjective w
    exact ⟨_, ⟨v, rfl⟩, chartGlobalEquiv_d B e' n v⟩

set_option maxHeartbeats 1500000 in
/-- The induced isomorphism of top cohomology is horizontal. -/
theorem chartGlobalTop_horizontal :
    (topCohomologyConnection B e').Horizontal (chartGlobalTopConnection B e')
      (chartGlobalTopEquiv B e').toLinearMap := by
  intro y
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (chartGlobalD B e' n)))
    (chartGlobal_horizontal B e' (n+1) w)

end Chart
end
end BinomialPowerSums.AffineRegular
