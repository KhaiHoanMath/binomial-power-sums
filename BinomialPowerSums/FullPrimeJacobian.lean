import BinomialPowerSums.FullPrimeDirections
import BinomialPowerSums.SharedPrimeIndependence

/-! # A Jacobian criterion over the field of all seed derivatives

An algebraic relation can be chosen simple in the last variable. Project
its complex coefficients to a rational series, retaining a nonzero
partial derivative. Both full-prime operations must kill the relation,
so their determinant vanishes.
-/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {x y a b c d : ℚ⟦X⟧}

abbrev baseRing := coefficientRing window 0
abbrev withSeries (x : ℚ⟦X⟧) := Algebra.adjoin baseRing ({liftQ x} : Set ℂ⟦X⟧)

private theorem first_poly (h : Directions x a b) (φ : Module.Dual ℚ ℂ)
    (P : Polynomial baseRing) :
    ∃ t, Directions (project φ (Polynomial.aeval (liftQ x) P)) (a*t) (b*t) := by
  induction P using Polynomial.induction_on with
  | C z =>
    refine ⟨0,?_⟩
    rw [Polynomial.aeval_C,mul_zero,mul_zero]
    exact Directions.const (project_mem z.property φ)
  | add P Q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩
    rw [map_add,map_add,mul_add,mul_add]
    exact hu.add hv
  | monomial n z ih =>
    obtain ⟨u,hu⟩ := ih
    let f := project φ (Polynomial.aeval (liftQ x) (Polynomial.C z * Polynomial.X^n))
    refine ⟨u*x+f,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X,proj_mul]
    convert hu.mul h using 1 <;> dsimp only [f] <;> ring

private theorem second_poly (h : Directions x a b) (g : Directions y c d)
    (φ : Module.Dual ℚ ℂ) (P : Polynomial (withSeries x)) :
    ∃ t, Directions (project φ (Polynomial.aeval (liftQ y) P))
      (a*t+c*project φ (Polynomial.aeval (liftQ y) P.derivative))
      (b*t+d*project φ (Polynomial.aeval (liftQ y) P.derivative)) := by
  induction P using Polynomial.induction_on with
  | C z =>
    rw [Polynomial.derivative_C,map_zero,map_zero,mul_zero,mul_zero,Polynomial.aeval_C]
    simp only [add_zero]
    have hz := z.property
    change z.val ∈ Algebra.adjoin baseRing ({liftQ x} : Set ℂ⟦X⟧) at hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨P,hP⟩ := hz
    change ∃ t, Directions (project φ z.val) (a*t) (b*t)
    rw [← hP]
    exact first_poly h φ P
  | add P Q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩
    simp only [map_add]
    convert hu.add hv using 1 <;> ring
  | monomial n z ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*y,?_⟩
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    simp only [map_mul,map_add,Polynomial.aeval_X,proj_mul]
    simp only [map_mul] at hu
    convert hu.mul g using 1 <;> ring

private theorem detect {w : ℂ⟦X⟧} (hw : w ≠ 0) :
    ∃ φ : Module.Dual ℚ ℂ, project φ w ≠ 0 := by
  have he : ∃ n, coeff n w ≠ 0 := by
    by_contra! hn
    exact hw (by ext i; simp [hn])
  obtain ⟨n,hn⟩ := he
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  exact ⟨φ, fun he => hφ (by rw [← coeff_project,he,map_zero])⟩

private theorem singular {u v : ℚ⟦X⟧} (hv : v ≠ 0)
    (ha : a*u+c*v = 0) (hb : b*u+d*v = 0) : a*d = b*c := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hv
  rw [zero_mul]
  linear_combination a*hb - b*ha

private theorem characteristic (x : ℚ⟦X⟧) : CharZero (withSeries x) := by
  constructor
  intro m n he
  have e := congrArg (algebraMap (withSeries x) ℂ⟦X⟧) he
  rw [map_natCast,map_natCast] at e
  have e₀ := congrArg (constantCoeff (R := ℂ)) e
  rw [map_natCast,map_natCast] at e₀
  exact Nat.cast_injective e₀

theorem transcendental_of_det (h : Directions x a b) (g : Directions y c d)
    (hne : a*d ≠ b*c) : Transcendental (withSeries x) (liftQ y) := by
  let : CharZero (withSeries x) := characteristic x
  intro halg
  obtain ⟨P,hP,hP'⟩ := simple_relation halg
  obtain ⟨φ,hφ⟩ := detect hP'
  obtain ⟨u,hu⟩ := second_poly h g φ P
  rw [hP,map_zero] at hu
  exact hne (singular hφ hu.zero.1 hu.zero.2)

end
end BinomialPowerSums.FullPrimeBlocks
