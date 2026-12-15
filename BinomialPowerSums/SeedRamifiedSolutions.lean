import BinomialPowerSums.SeedRamifiedCover
import BinomialPowerSums.GeometricObstructionEuler

/-! # From an independent scalar solution family to a ramified lattice

On a cyclic differential module a uniform bound on the logarithm
degree of the values at the cyclic generator automatically holds at
every vector. This gives a full Laurent frame for the actual scalar
operator quotient.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open DifferentialBound DifferentialEquation HarmonicPeriods
variable [Algebra QK E] [Differential E]
  {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

private theorem poly_on_span (h : IsCover he hc) {f : V →ₗ[QK] E}
    (hf : D.IsSolution f) {u : V} (hu : D.cyclic u = ⊤)
    (hp : ∃ p : L[X], f u = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0) (v : V) :
    ∃ p : L[X], evaluate hc p = f v ∧ ∀ k, b ≤ k → p.coeff k = 0 := by
  have hm : v ∈ D.cyclic u := by rw [hu]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k,rfl⟩ := hx
    dsimp only
    induction k with
    | zero =>
      obtain ⟨p,hp,hdeg⟩ := hp
      rw [Function.iterate_zero_apply,hp]
      exact rotate_polynomial hc p hdeg
    | succ k ih =>
      obtain ⟨p,hp,hdeg⟩ := ih
      rw [Function.iterate_succ_apply',← hf,← hp]
      exact h.derivative p hdeg
  | zero => exact ⟨0,by rw [map_zero,map_zero],by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,hdeg⟩ := hx
    obtain ⟨q,hq,hdeg'⟩ := hy
    exact ⟨p+q,by rw [map_add,map_add,hp,hq],fun k hk =>
      by rw [coeff_add,hdeg k hk,hdeg' k hk,add_zero]⟩
  | smul a x _ hx =>
    obtain ⟨p,hp,hdeg⟩ := hx
    exact ⟨C (pull he (baseMap a))*p,
      by rw [map_mul,hp,LinearMap.map_smul,Algebra.smul_def,h.scalar],
      fun k hk => by rw [coeff_C_mul,hdeg k hk,mul_zero]⟩

/-- Full rank and bounded logarithm degree suffice without cyclicity. -/
theorem IsCover.hasFrame_of_family (h : IsCover he hc)
    (B : Module.Basis (Fin n) QK V) (f : Fin n → V →ₗ[QK] E)
    (hf : ∀ i, D.IsSolution (f i)) (hli : LinearIndependent E f)
    (hp : ∀ i v, ∃ p : L[X], evaluate hc p = f i v ∧ ∀ k, b ≤ k → p.coeff k = 0) :
    HasFrameAt he D b := by
  choose p hp hdeg using hp
  let P : Fin n → V →+ L[X] := fun i => {
    toFun := p i
    map_zero' := evaluate_injective hc (by rw [hp,map_zero,map_zero])
    map_add' := fun v w => evaluate_injective hc (by rw [hp,map_add,map_add,hp,hp]) }
  have hv (i v) : evaluate hc (P i v) = f i v := hp i v
  refine hasFrame_of_polynomials he B P ?_ ?_ hdeg ?_
  · intro i a v
    apply evaluate_injective hc
    rw [hv,LinearMap.map_smul,Algebra.smul_def,h.scalar,map_mul,hv]
  · intro i v k
    have ht : C (e : L) * P i (z • D.deriv v) = total (P i v) := by
      apply evaluate_injective hc
      rw [map_mul,evaluate_C,map_natCast,map_natCast,hv,LinearMap.map_smul,Algebra.smul_def,
        ← hf i,h.chain,← hv,evaluate_total]
    simpa only [coeff_C_mul,total_coeff] using congrArg (fun q : L[X] => q.coeff k) ht
  · intro a ha
    have hz (i) : ∑ j, f i (B j) * evaluate hc (C (a j)) = 0 := by
      simpa only [map_sum,map_mul,hv,map_zero] using congrArg (evaluate hc) (ha i)
    have heq := full_rank B hli (fun j => evaluate hc (C (a j))) hz
    funext j
    apply C_injective
    apply evaluate_injective hc
    rw [Pi.zero_apply,map_zero,map_zero]
    simpa only [Pi.zero_apply,map_zero] using congrFun heq j

theorem IsCover.hasFrame_of_cyclic (h : IsCover he hc)
    (B : Module.Basis (Fin n) QK V) {u : V} (hu : D.cyclic u = ⊤)
    (f : Fin n → V →ₗ[QK] E) (hf : ∀ i, D.IsSolution (f i))
    (hi : LinearIndependent ℂ (fun i => f i u))
    (hp : ∀ i, ∃ p : L[X], f i u = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0) :
    HasFrameAt he D b := by
  exact h.hasFrame_of_family B f hf (independent_of_values hf h.constants u hi)
    (fun i => poly_on_span h (hf i) hu (hp i))

variable [DifferentialAlgebra QK E]

/-- Full independent scalar solutions with logarithm degrees below `b`
yield a nilpotent frame of index at most `b` for the least operator. -/
theorem IsCover.hasFrame_of_scalar (h : IsCover he hc)
    {f : PowerSeries ℚ} (hμ : IsLeast {j | HasRationalOrderAtMost j f} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R f)
    (hl : R (Fin.last n) ≠ 0) (g : Fin n → E)
    (hsol : ∀ i, ∑ j, algebraMap QK E (R j) * (Differential.deriv^[j.val]) (g i) = 0)
    (hi : LinearIndependent ℂ g)
    (hp : ∀ i, ∃ p : L[X], g i = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0) :
    HasFrameAt he (scalarOperatorConnection (differentialCoefficients R)) b := by
  let B := (minimalDerivativeBasis hμ).map (minimalOperatorEquiv hμ hR hl).symm
  have hsol' (i) : Finsupp.linearCombination QK
      (fun j => (Differential.deriv^[j]) (g i)) (differentialCoefficients R) = 0 := by
    simpa only [differentialCoefficients,map_sum,Finsupp.linearCombination_single,Algebra.smul_def]
      using hsol i
  choose u hu heq using fun i => solution_on_scalarOperatorConnection (hsol' i)
  exact h.hasFrame_of_cyclic B (generator_cyclic _) u hu
    (by simpa only [generator,heq] using hi)
    (fun i => by rw [generator,heq]; exact hp i)

end
end BinomialPowerSums.GeometricObstruction.Ramified
