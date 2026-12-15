import BinomialPowerSums.SeedRamifiedEquivalence

/-! # Differentiating a solution in the formal logarithm

The logarithm derivative commutes with the total Euler derivative.
Differentiating the polynomial representative of a horizontal functional
therefore gives another horizontal functional. Its coordinates in a
fundamental system are complex constants.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Square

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
attribute [local instance] instDifferentialL
attribute [local instance] instCharZeroL

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open Exponential
local notation "oneC" => (one_ne_zero : (1 : ℂ) ≠ 0)
variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

private theorem total_commute (p : L[X]) : derivative (total p) = total (derivative p) := by
  apply Polynomial.ext
  intro k
  rw [coeff_derivative,total_coeff,total_coeff,coeff_derivative,coeff_derivative,
    Derivation.leibniz,map_add,Derivation.map_one_eq_zero,Derivation.map_natCast]
  simp only [smul_eq_mul]
  ring

variable [Algebra QK E] [Differential E] (h : IsCover he oneC)

include h in
theorem scalar {P : V →+ L[X]} {f : V →ₗ[QK] E} (hp : ∀ v, inc (P v) = f v)
    (a : QK) (v : V) : P (a • v) = C (pull he (baseMap a)) * P v := by
  apply RatFunc.algebraMap_injective L
  change inc _ = inc _
  rw [hp,LinearMap.map_smul,Algebra.smul_def,h.scalar,eval_coeff,map_mul,hp]

include h in
theorem horizontal_iff {P : V →+ L[X]} {f : V →ₗ[QK] E} (hp : ∀ v, inc (P v) = f v) :
    D.IsSolution f ↔ ∀ v, total (P v) = C (e : L) * P (z • D.deriv v) := by
  have hn : (e : E) * algebraMap QK E z ≠ 0 :=
    mul_ne_zero (by exact_mod_cast he.ne') ((map_ne_zero_iff _ (algebraMap QK E).injective).mpr
      (RatFunc.X_ne_zero : z ≠ 0))
  unfold Connection.IsSolution
  apply forall_congr'
  intro v
  rw [← (evaluate_injective oneC).eq_iff, evaluate_total,map_mul,evaluate_C,
    map_natCast,map_natCast,eval_coeff,eval_coeff,hp,hp,LinearMap.map_smul,
    Algebra.smul_def,← h.chain,← mul_assoc,← mul_assoc]
  exact (mul_right_inj' hn).symm

include h in
theorem derivative_horizontal {P : V →+ L[X]} {f : V →ₗ[QK] E}
    (hf : D.IsSolution f) (hp : ∀ v, inc (P v) = f v) :
    ∃ g : V →ₗ[QK] E, D.IsSolution g ∧ ∀ v, inc (derivative (P v)) = g v := by
  let g : V →ₗ[QK] E := {
    toFun v := inc (derivative (P v))
    map_add' := fun v w => by rw [map_add,map_add,map_add]
    map_smul' := fun a v => by
      rw [scalar h hp,derivative_C_mul,map_mul,RingHom.id_apply,Algebra.smul_def,
        h.scalar,eval_coeff] }
  refine ⟨g,?_,fun _ => rfl⟩
  let Q := derivative.toAddMonoidHom.comp P
  apply (horizontal_iff h (P := Q) (fun _ => rfl)).mpr
  intro v
  change total (derivative (P v)) = C (e : L) * derivative (P (z • D.deriv v))
  rw [← total_commute,(horizontal_iff h hp).mp hf v,derivative_C_mul]

include h in
theorem derivative_matrix (B : Module.Basis (Fin n) QK V)
    {f : Fin n → V →ₗ[QK] E} {P : Fin n → V →+ L[X]}
    (hi : LinearIndependent E f) (hf : ∀ i, D.IsSolution (f i))
    (hp : ∀ i v, inc (P i v) = f i v) :
    ∃ N : Matrix (Fin n) (Fin n) ℂ, ∀ i v,
      derivative (P i v) = ∑ j, C (algebraMap ℂ L (N i j)) * P j v := by
  by_cases hn : n = 0
  · subst n; exact ⟨0,fun i => Fin.elim0 i⟩
  have : NeZero n := ⟨hn⟩
  have := B.finiteDimensional_of_finite
  have htop : Submodule.span E (Set.range f) = ⊤ :=
    hi.span_eq_top_of_card_eq_finrank (by
      rw [Module.finrank_linearMap_self,Module.finrank_eq_card_basis B])
  have row (i : Fin n) : ∃ a : Fin n → ℂ, ∀ v,
      derivative (P i v) = ∑ j, C (algebraMap ℂ L (a j)) * P j v := by
    obtain ⟨g,hg,heq⟩ := derivative_horizontal h (hf i) (hp i)
    have hm : g ∈ Submodule.span E (Set.range f) := by rw [htop]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hm
    have hconst := Connection.constants_of_solution_sum Finset.univ a f hf hi (by rw [ha]; exact hg)
    choose c hc using fun j => h.constants _ (hconst j (Finset.mem_univ j))
    refine ⟨c,fun v => ?_⟩
    apply RatFunc.algebraMap_injective L
    change inc _ = inc _
    rw [heq,← ha,LinearMap.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply,smul_eq_mul,hc,IsScalarTower.algebraMap_apply ℂ L E,
      map_mul,hp,RatFunc.algebraMap_C]
    rfl
  choose a ha using row
  exact ⟨Matrix.of a,ha⟩

end
end BinomialPowerSums.GeometricObstruction.Ramified.Square
