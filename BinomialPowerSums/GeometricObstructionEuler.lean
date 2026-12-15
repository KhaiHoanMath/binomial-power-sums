import BinomialPowerSums.GeometricObstructionLattice
import BinomialPowerSums.FrobeniusVariationIndependence
import Mathlib.Tactic.Module

/-! # Logarithmic lattices from cyclic Euler equations

If a cyclic generator v has θᵈv in z times the lattice on the first d
Euler derivatives, this lattice has nilpotent residue of index at most d.
This reduces upper bounds on the minimal operator module to a single
relation on its identity class.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods FrobeniusVariations
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "Op" => ℕ →₀ QK

variable {V : Type} [AddCommGroup V] [Module QK V]

/-- Euler operator of a connection over the rational function field. -/
def euler (D : Connection QK V) (v : V) : V := z • D.deriv v

/-- The first d Euler derivatives, starting with the generator itself. -/
def frame (D : Connection QK V) (v : V) (d : ℕ) (i : Fin d) : V :=
  (euler D)^[i.val] v

private theorem factors_zero (D : Connection QK V) (v : V) (k : ℕ) :
    factors D (List.replicate k 0) v = (euler D)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [factors_cons,shift,ih,Rat.cast_zero,zero_smul,sub_zero,
      Function.iterate_succ_apply',euler]

variable {D : Connection QK V} {v : V} {d : ℕ}

private theorem span_frame (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (hθ : ∀ i, euler D (frame D v d i) ∈ lattice (frame D v d)) :
    ∀ w : V, ∃ c : Fin d → QK, ∑ i, c i • frame D v d i = w := by
  let S := Submodule.span QK (Set.range (frame D v d))
  have hS : D.Stable S := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨a,_,ha⟩ := hθ i
      have hmem : euler D (frame D v d i) ∈ S :=
        (Submodule.mem_span_range_iff_exists_fun QK).mpr ⟨a,ha⟩
      simpa only [euler,smul_smul,inv_mul_cancel₀ (show z ≠ 0 from RatFunc.X_ne_zero),one_smul] using
        S.smul_mem z⁻¹ hmem
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul a x hx ih =>
      rw [D.leibniz]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ ih)
  have hle : D.cyclic v ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact Submodule.subset_span (show v ∈ Set.range (frame D v d) from ⟨⟨0,hd⟩,rfl⟩)
    | succ n ih =>
      change (D.deriv^[n+1]) v ∈ S
      rw [Function.iterate_succ_apply']
      exact hS _ ih
  rw [hc] at hle
  exact fun w => (Submodule.mem_span_range_iff_exists_fun QK).mp (hle (Submodule.mem_top : w ∈ ⊤))

/-- A cyclic Euler equation with indicial polynomial Tᵈ provides an
actual residue bound on the module over the original field. -/
theorem residueBound_of_cyclic (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (hrel : ∃ w ∈ lattice (frame D v d), (euler D)^[d] v = z • w) :
    ResidueBound D d := by
  let M := lattice (frame D v d)
  have hθ (i : Fin d) : euler D (frame D v d i) ∈ M := by
    rw [frame,← Function.iterate_succ_apply' (euler D)]
    rcases Nat.eq_or_lt_of_le i.isLt with hi | hi
    · obtain ⟨w,hw,he⟩ := hrel
      rw [hi,he]
      exact lattice_smul hw regular_z
    · exact generator_mem (frame D v d) ⟨i.val+1,hi⟩
  apply residueBound_of_generators (span_frame hd hc hθ) hθ [] (by simp)
  intro i
  rw [List.append_nil,factors_zero,frame,← Function.iterate_add_apply,
    add_comm,Function.iterate_add_apply]
  suffices ∀ j : ℕ, ∃ w ∈ M, (euler D)^[j] ((euler D)^[d] v) = z • w from this i.val
  intro j
  induction j with
  | zero => exact hrel
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hθw : euler D w ∈ M := by
      have h := shift_lattice hθ 0 hw
      simpa only [euler,M,shift,Rat.cast_zero,zero_smul,sub_zero] using h
    refine ⟨w + euler D w,M.add_mem hw hθw,?_⟩
    rw [Function.iterate_succ_apply',he,euler,D.leibniz,
      show Differential.deriv z = 1 from rationalParameter_X,one_smul]
    rfl

/-- Identity class in the cyclic scalar module. -/
def generator (P : Op) : ScalarModule P :=
  Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))

theorem generator_deriv (P : Op) (n : ℕ) :
    ((scalarOperatorConnection P).deriv^[n]) (generator P) =
      Submodule.Quotient.mk (Finsupp.single n (1 : QK)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,scalar_derivative_monomial]

theorem generator_cyclic (P : Op) : (scalarOperatorConnection P).cyclic (generator P) = ⊤ := by
  apply top_unique
  intro u hu
  clear hu
  let S := (differentialRightProduct P).range
  obtain ⟨R,rfl⟩ := S.mkQ_surjective u
  let T := (scalarOperatorConnection P).cyclic (generator P)
  induction R using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact T.zero_mem
  | add u v hu hv => rw [map_add]; exact T.add_mem hu hv
  | single i a =>
    rw [show Finsupp.single i a = a • Finsupp.single i (1 : QK) by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
    apply T.smul_mem
    apply Submodule.subset_span
    exact ⟨i,generator_deriv P i⟩

/-- The ordinary-derivative equation satisfied by the identity class. -/
theorem generator_equation {d : ℕ} (P : Fin d → QK) :
    ∑ i, P i • ((scalarOperatorConnection (differentialCoefficients P)).deriv^[i.val])
      (generator (differentialCoefficients P)) = 0 := by
  let R := differentialCoefficients P
  let S := (differentialRightProduct R).range
  have h : S.mkQ R = 0 := by
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    exact ⟨Finsupp.single 0 1,by simp [differentialRightProduct]⟩
  rw [← h]
  change _ = S.mkQ (∑ i, Finsupp.single i.val (P i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [generator_deriv,show Finsupp.single i.val (P i) = P i • Finsupp.single i.val (1 : QK) by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul]
  rfl

end
end BinomialPowerSums.GeometricObstruction
