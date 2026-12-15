import BinomialPowerSums.ComparisonProjective
import BinomialPowerSums.ComparisonPositiveImage

/-!
# From integral cochains to the projective curvature bound

We work with integral cocycles mapping to a spanning family in rational
cohomology. Their image may have torsion before mapping to characteristic
zero. We need neither injective reduction on cohomology nor base change
for kernels of the differential. If a reduced cycle bounds, lift the
primitive and divide the difference by p on cochains. Torsion freeness
makes the quotient a cycle. Finite generation bounds its image.

All the reduction data below concern cochains. The degree in question is
specified by the chosen representative of each basis element.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter AffineComparison.Logarithmic
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local notation "QK" => RatFunc ℚ

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type}
  {D : Connection QK V} {B : Module.Basis ι QK V} {j p : ℕ}

structure Cochains (D : Connection QK V) (B : Module.Basis ι QK V) where
  C : Type
  [add : AddCommGroup C]
  d : C →+ C
  T : C →+ C
  square : ∀ x, d (d x) = 0
  commute : Function.Commute T d
  project : C →+ V
  exact_zero : ∀ x, project (d x) = 0
  horizontal : ∀ x, d x = 0 → project (T x) = euler D (project x)
  rep : ι → C
  closed : ∀ i, d (rep i) = 0
  value : ∀ i, project (rep i) = B i

attribute [local instance] Cochains.add

namespace Cochains
variable (M : Cochains D B)

/-- An integral complex and its quotient on cochains. -/
structure Fiber (p j : ℕ) where
  E : Type
  [add : AddCommGroup E]
  K : Filtered p j E
  red : M.C →+ E
  surj : Function.Surjective red
  kernel : ∀ x, red x = 0 → ∃ y, x = p • y
  cancel : ∀ x : M.C, p • x = 0 → x = 0
  differential : Function.Semiconj red M.d K.d
  operator : Function.Semiconj red M.T K.T
  degree : ∀ i, red (M.rep i) ∈ K.degree

attribute [local instance] Fiber.add

theorem divide (F : M.Fiber p j) {x : M.C} (hx : M.d x = 0)
    (h : ∃ y, F.red x = F.K.d y) :
    ∃ z, M.d z = 0 ∧ M.project x = p • M.project z := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨a,rfl⟩ := F.surj y
  obtain ⟨z,hz⟩ := F.kernel (x - M.d a) (by rw [map_sub,F.differential a,hy,sub_self])
  have he := congrArg M.d hz
  rw [map_sub,hx,M.square,sub_zero,map_nsmul] at he
  refine ⟨z,F.cancel _ he.symm,?_⟩
  simpa only [map_sub,M.exact_zero,sub_zero,map_nsmul] using congrArg M.project hz

private theorem intertwine {x : M.C} (hx : M.d x = 0) (n : ℕ) :
    M.project (M.T^[n] x) = (euler D)^[n] (M.project x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : M.d (M.T^[n] x) = 0 := by
      rw [M.commute.symm.iterate_right n x,hx]
      exact Function.iterate_fixed (map_zero M.T) n
    rw [Function.iterate_succ_apply',M.horizontal _ h,ih,Function.iterate_succ_apply']

theorem iterate {x : M.C} (hx : M.d x = 0) (p n : ℕ) :
    M.d ((curvature M.T p)^[n] x) = 0 ∧
    M.project ((curvature M.T p)^[n] x) = (curvature (euler D) p)^[n] (M.project x) := by
  induction n with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (curvature (euler D) p)]
    constructor
    · rw [curvature_apply,map_sub,M.commute.symm _,M.commute.symm.iterate_right p _,
        ih.1,map_zero,Function.iterate_fixed (map_zero M.T) p,sub_zero]
    · rw [curvature_apply,map_sub,M.horizontal _ ih.1,M.intertwine ih.1 p,ih.2,curvature_apply]

theorem divisible (F : M.Fiber p j) (hp : p.Prime) (i : ι) :
    ∃ z, M.d z = 0 ∧ (curvature (euler D) p)^[j+1] (B i) = p • M.project z := by
  obtain ⟨hd,he⟩ := M.iterate (M.closed i) p (j+1)
  rw [← M.value i,← he]
  have h : Function.Semiconj F.red (curvature M.T p) (curvature F.K.T p) :=
    fun x => (map_sub F.red _ _).trans
      (congrArg₂ (· - ·) (F.operator x) (F.operator.iterate_right p x))
  apply M.divide F hd
  rw [h.iterate_right (j+1) _]
  exact F.K.curvature_exact hp (F.degree i) (by rw [← F.differential _,M.closed,map_zero])


/-- The image of the integral cycles lies in a finite module over
a finitely generated order, independently of p. -/
def FiniteImage : Prop :=
  ∃ (s : Finset QK) (u : Finset V), ∀ x, M.d x = 0 →
    ∃ a : V → QK, (∀ v ∈ u, a v ∈ Algebra.adjoin ℤ (s : Set QK)) ∧
      M.project x = ∑ v ∈ u, a v • v

theorem curvatureBound [Fintype ι] (hi : M.FiniteImage)
    (hf : ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ Nonempty (M.Fiber p j)) :
    CurvatureBound D (j+1) := by
  choose P hP hp hF using hf
  have hpr : Primes P := ⟨hp,tendsto_atTop_mono hP tendsto_id⟩
  obtain ⟨s,u,hu⟩ := hi
  apply matrix_curvature_bound hpr B
  have hc := eventually_all.mpr (fun k => LocalSpan.good s u (B.coord k) hpr)
  filter_upwards [hc] with i hgood
  obtain ⟨F⟩ := hF i
  intro a
  obtain ⟨z,hz,he⟩ := M.divisible F (hp i) a
  obtain ⟨b,hb,hb'⟩ := hu z hz
  have hloc : LocalSpan s u (P i) (M.project z) :=
    ⟨1,(hp i).not_dvd_one,b,hb,by rw [one_smul,hb']⟩
  exact ⟨M.project z,fun k => hgood k _ hloc,he⟩

end Cochains

/-- A characteristic-zero cochain model with good quotients on
cochains at an unbounded set of primes. -/
def CochainModel (D : Connection QK V) (j : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Module.Basis (Fin n) QK V) (M : Cochains D B),
    M.FiniteImage ∧ ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ Nonempty (M.Fiber p j)

theorem CochainModel.bound (h : CochainModel D j) : CurvatureBound D (j+1) := by
  obtain ⟨_,_,M,hi,hf⟩ := h
  exact M.curvatureBound hi hf

open AlgebraicGeometry CategoryTheory ParameterCotangent ProjectivePolynomialChart
attribute [local instance] HasDerivedCategory.standard

def ProjectiveCochainsBelow (q : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK))
    [Smooth p] (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) QK),
    IsClosedImmersion i → i ≫ structureMap (Option (Fin n)) QK = p →
    CochainModel (gaussManinConnection p d) d

theorem ProjectiveCochainsBelow.curvature {q : ℕ} (h : ProjectiveCochainsBelow q) :
    AffineComparison.ProjectiveCurvatureBelow q := by
  intro d hd hq X p hs n i hi he
  exact (h d hd hq X p n i hi he).bound

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
