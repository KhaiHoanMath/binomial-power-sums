import BinomialPowerSums.GeometricDegreeBoundary
import BinomialPowerSums.GeometricDegreeCech
import BinomialPowerSums.GeometricDegreeParameter

/-! # The degree-one calculation for smooth two-chart curves

In characteristic p, choose a lift on the smooth chart and extend it
along the first overlap map by formal étaleness. The square-zero result
applies to the resulting Čech connection for every choice of the second
map. The arithmetic obstruction also applies directly to such reductions
of a rational model.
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

variable {p : ℕ}
namespace Parameter

variable (k : Type) [Field k]
local notation "F" => RatFunc k
attribute [local instance] differential

/-- On two copies of a smooth chart with cyclic cotangent module,
the Euler connection on the Čech quotient can be constructed with
square-zero p-curvature. -/
theorem curve [CharP k p] (hp : p.Prime)
    (A B : Type) [CommRing A] [Algebra F A] [Algebra.FormallySmooth F A]
    [CommRing B] [Algebra F B] (l r : A →ₐ[F] B)
    (het : letI := l.toAlgebra; Algebra.FormallyEtale A B)
    (u : Ω[A⁄F]) (hu : Submodule.span A {u} = ⊤) :
    ∃ T : Lifts l r, ∀ v : H₁ l r, (curvature T.connection.deriv p)^[2] v = 0 := by
  let := l.toAlgebra
  let : Algebra.FormallyEtale A B := het
  obtain ⟨P,_,_⟩ := chart k hp A
  have hbase (a : F) : liftEtale B P.P (algebraMap F B a) =
      algebraMap F B a′ := by
    rw [← l.commutes,← l.commutes]
    change liftEtale B P.P (algebraMap A B (algebraMap F A a)) =
      algebraMap A B (algebraMap F A a′)
    rw [liftEtale_algebraMap,P.onBase]
  let O : Lift F B := ⟨liftEtale B P.P,hbase⟩
  have hl (a) : l (P.P a) = O.P (l a) := (liftEtale_algebraMap B P.P a).symm
  exact ⟨cechLifts l r P P O hl u hu,(restricted k hp).cech_square l r P P O hl u hu⟩

end Parameter

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {B : Module.Basis ι QK V}

/-- A direct comparison with a characteristic-p cohomology group carrying
an operator. The kernel condition is injectivity modulo p. -/
structure CohomologyMap (R : Model D B) (p : ℕ) {W : Type} [AddCommGroup W]
    (T : W →+ W) where
  reduce : R.lattice →+ W
  horizontal : Function.Semiconj reduce R.action T
  detect : ∀ x, reduce x = 0 → ∃ y, x = p • y

theorem CohomologyMap.matrixBound {R : Model D B} {W : Type} [AddCommGroup W]
    {T : W →+ W} (L : CohomologyMap R p T) {b : ℕ}
    (hp : p.Prime) (hg : ∀ a ∈ orderRing R.generators, Good p (baseMap a))
    (h : ∀ v, (curvature T p)^[b] v = 0) :
    letI : Fact p.Prime := ⟨hp⟩
    MatrixBound D B p b := by
  let : Fact p.Prime := ⟨hp⟩
  have hU : Function.Semiconj (fun x : R.lattice => (x : V)) R.action (euler D) :=
    fun _ => rfl
  have hψ : Function.Semiconj (fun x : R.lattice => (x : V)) (curvature R.action p)
      (curvature (euler D) p) := by
    intro x
    exact congrArg₂ (· - ·) (hU x) (hU.iterate_right p x)
  have hr : Function.Semiconj L.reduce (curvature R.action p) (curvature T p) := by
    intro x
    rw [curvature_apply,curvature_apply,map_sub,L.horizontal x,L.horizontal.iterate_right p x]
  intro i
  let x : R.lattice := ⟨B i,R.basis i⟩
  obtain ⟨y,hy⟩ := L.detect _ ((hr.iterate_right b x).trans (h _))
  refine ⟨y,fun k => hg _ (y.prop k),?_⟩
  exact (hψ.iterate_right b x).symm.trans (congrArg (fun x : R.lattice => (x : V)) hy)

/-- A single geometric reduction to a two-chart curve yields the matrix
bound at this prime, provided the integral model has good coefficients. -/
theorem curve_matrixBound {R : Model D B}
    {K A S : Type} [Field K] [Differential K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] (l r : A →ₐ[K] S) (P Q : Lift K A) (O : Lift K S)
    (hl : ∀ a, l (P.P a) = O.P (l a)) (u : Ω[A⁄K]) (hu : Submodule.span A {u} = ⊤)
    (h : Restricted K p) (hg : ∀ a ∈ orderRing R.generators, Good p (baseMap a))
    (L : CohomologyMap R p (cechLifts l r P Q O hl u hu).connection.deriv) :
    letI : Fact p.Prime := ⟨h.prime⟩
    MatrixBound D B p 2 :=
  L.matrixBound h.prime hg (h.cech_square l r P Q O hl u hu)

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
