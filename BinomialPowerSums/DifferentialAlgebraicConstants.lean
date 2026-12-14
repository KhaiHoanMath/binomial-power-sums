import BinomialPowerSums.EtaleDerivations
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Constants and derivations in algebraic overfields

An algebraic differential extension has no new constants when the original
constant field is algebraically closed. The proof differentiates the monic
minimal polynomial of a constant: the resulting polynomial has smaller
degree, so all of its coefficients vanish. We also construct the unique
extension of a characteristic-zero derivation to an algebraic closure.
-/

namespace BinomialPowerSums.DifferentialAlgebraic

open Polynomial RelativePeriodAlgebra IntermediateField
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

section Constants

variable {C F E : Type*} [Field C] [Field F] [Field E]
  [Algebra C F] [Algebra F E] [Algebra C E] [IsScalarTower C F E]
  [Differential F] [Differential E] [DifferentialAlgebra F E]

/-- Differentiating the coefficients of a monic polynomial strictly
decreases its degree. -/
theorem monic_mapCoeffs_degree_lt {p : F[X]} (hp : p.Monic) :
    (Differential.mapCoeffs p).degree < p.degree := by
  rw [Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [Differential.coeff_mapCoeffs]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [← Polynomial.leadingCoeff, hp]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp

/-- Every coefficient of the minimal polynomial of an algebraic constant
is itself constant. -/
theorem minpoly_coeff_constant {x : E} (hx : IsAlgebraic F x) (hd : x′ = 0)
    (n : ℕ) : ((minpoly F x).coeff n)′ = 0 := by
  have hroot : aeval x (Differential.mapCoeffs (minpoly F x)) = 0 := by
    have h := Differential.deriv_aeval_eq x (minpoly F x)
    simpa only [minpoly.aeval, map_zero, hd, mul_zero, add_zero] using h.symm
  have hz : Differential.mapCoeffs (minpoly F x) = 0 := by
    by_contra hn
    exact (minpoly.degree_le_of_ne_zero F x hn hroot).not_gt
      (monic_mapCoeffs_degree_lt (minpoly.monic hx.isIntegral))
  simpa only [Differential.coeff_mapCoeffs, Polynomial.coeff_zero] using
    congrArg (fun p : F[X] => p.coeff n) hz

/-- A constant algebraic over the differential field is already algebraic
over its constant field. -/
theorem constant_isAlgebraic
    (hc : ∀ a : F, a′ = 0 → ∃ c : C, a = algebraMap C F c)
    {x : E} (hx : IsAlgebraic F x) (hd : x′ = 0) : IsAlgebraic C x := by
  have hp : minpoly F x ∈ Polynomial.lifts (algebraMap C F) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    obtain ⟨c,hc⟩ := hc _ (minpoly_coeff_constant hx hd n)
    exact ⟨c,hc.symm⟩
  obtain ⟨p,hp⟩ := (Polynomial.mem_lifts _).mp hp
  refine ⟨p,?_,?_⟩
  · intro h
    apply minpoly.ne_zero hx.isIntegral
    rw [← hp,h,Polynomial.map_zero]
  · have h : aeval x (p.map (algebraMap C F)) = 0 := hp ▸ minpoly.aeval F x
    simpa only [Polynomial.aeval_map_algebraMap] using h

/-- Algebraic extension introduces no constants over an algebraically
closed constant field. -/
theorem no_new_constants [IsAlgClosed C]
    (hc : ∀ a : F, a′ = 0 → ∃ c : C, a = algebraMap C F c)
    {x : E} (hx : IsAlgebraic F x) (hd : x′ = 0) :
    ∃ c : C, x = algebraMap C E c := by
  have h := constant_isAlgebraic hc hx hd
  have : Algebra.IsAlgebraic C C⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have he : C⟮x⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic C⟮x⟯
  have hx' := IntermediateField.mem_adjoin_simple_self C x
  rw [he] at hx'
  obtain ⟨c,hc⟩ := hx'
  exact ⟨c,hc.symm⟩

end Constants

section Closure

variable (F : Type*) [Field F] [CharZero F] [Differential F]

/-- The extension of the original derivation to its algebraic closure. -/
def closureDerivation : Derivation ℤ (AlgebraicClosure F) (AlgebraicClosure F) := by
  have : Algebra.FormallyEtale F (AlgebraicClosure F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact liftEtale (AlgebraicClosure F) (Differential.deriv : Derivation ℤ F F)

@[simp] theorem closureDerivation_algebraMap (a : F) :
    closureDerivation F (algebraMap F (AlgebraicClosure F) a) =
      algebraMap F (AlgebraicClosure F) a′ := by
  have : Algebra.FormallyEtale F (AlgebraicClosure F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact liftEtale_algebraMap (AlgebraicClosure F) (Differential.deriv : Derivation ℤ F F) a

/-- The closure is a differential field, using the uniquely extended
derivation. This instance is opt-in. -/
@[instance_reducible] def closureDifferential : Differential (AlgebraicClosure F) :=
  ⟨closureDerivation F⟩

attribute [local instance] closureDifferential

theorem closureDifferentialAlgebra :
    DifferentialAlgebra F (AlgebraicClosure F) :=
  ⟨closureDerivation_algebraMap F⟩

/-- Uniqueness of extension of the differential-field structure. -/
theorem closureDerivation_unique (D : Derivation ℤ (AlgebraicClosure F) (AlgebraicClosure F))
    (hD : ∀ a : F, D (algebraMap F (AlgebraicClosure F) a) =
      algebraMap F (AlgebraicClosure F) a′) : D = closureDerivation F := by
  have : Algebra.FormallyEtale F (AlgebraicClosure F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  apply etale_derivation_ext (A := F) (AlgebraicClosure F)
  intro a
  rw [hD,closureDerivation_algebraMap]

end Closure

end
end BinomialPowerSums.DifferentialAlgebraic
