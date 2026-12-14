import BinomialPowerSums.SymplecticPolynomialAxes
import BinomialPowerSums.SymplecticTransvectionGeneration
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# A cyclic transvection axis and a regular unipotent generate the symplectic group

In dimension four, a full length-four nilpotent chain gives a spanning
cubic polynomial curve through the positive powers of its unipotent.
If the initial vector is an available transvection axis, every natural
point on this curve is also an axis. The polynomial-axis theorem then
gives every transvection axis and hence the entire symplectic group.
All assumptions in this generic criterion are explicit.
-/

namespace BinomialPowerSums.UnipotentCubicAxes

open SymplecticTransvectionClosure SymplecticPolynomialAxes
noncomputable section
variable {C V : Type*} [Field C] [CharZero C] [AddCommGroup V] [Module C V]
  (N : V →ₗ[C] V) (w : V)

def chain : Fin 4 → V := ![w,N w,N (N w),N (N (N w))]

omit [CharZero C] in
theorem chain_independent (h4 : N (N (N (N w))) = 0) (h3 : N (N (N w)) ≠ 0) :
    LinearIndependent C (chain N w) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hsum : c 0 • w + c 1 • N w + c 2 • N (N w) + c 3 • N (N (N w)) = 0 := by
    simpa [Fin.sum_univ_succ,chain,add_assoc] using hc
  have htop := congrArg (fun v => N (N (N v))) hsum
  simp only [map_add,map_smul,h4,map_zero,smul_zero,add_zero] at htop
  have h0 : c 0 = 0 := (smul_eq_zero.mp htop).resolve_right h3
  have hnext := congrArg (fun v => N (N v)) hsum
  simp only [map_add,map_smul,h4,map_zero,h0,zero_smul,smul_zero,add_zero,zero_add] at hnext
  have h1 : c 1 = 0 := (smul_eq_zero.mp hnext).resolve_right h3
  have hthird := congrArg N hsum
  simp only [map_add,map_smul,h4,map_zero,h0,h1,zero_smul,smul_zero,add_zero,zero_add] at hthird
  have h2 : c 2 = 0 := (smul_eq_zero.mp hthird).resolve_right h3
  simp only [h0,h1,h2,zero_smul,zero_add] at hsum
  have h3c : c 3 = 0 := (smul_eq_zero.mp hsum).resolve_right h3
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3c

/-- Monomial coefficients of the cubic binomial orbit polynomial. -/
def coefficients : Fin 4 → V :=
  ![w,
    N w - (1/2 : C) • N (N w) + (1/3 : C) • N (N (N w)),
    (1/2 : C) • N (N w) - (1/2 : C) • N (N (N w)),
    (1/6 : C) • N (N (N w))]

theorem coefficients_span [FiniteDimensional C V] (hdim : Module.finrank C V = 4)
    (h4 : N (N (N (N w))) = 0) (h3 : N (N (N w)) ≠ 0) :
    Submodule.span C (Set.range (coefficients N w)) = ⊤ := by
  let S := Submodule.span C (Set.range (coefficients N w))
  have hp (i : Fin 4) : coefficients N w i ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have he1 : N w = coefficients N w 1 + coefficients N w 2 + coefficients N w 3 := by
    change N w = (N w - (1/2 : C) • N (N w) + (1/3 : C) • N (N (N w))) +
      ((1/2 : C) • N (N w) - (1/2 : C) • N (N (N w))) +
        (1/6 : C) • N (N (N w))
    module
  have he2 : N (N w) = (2 : C) • coefficients N w 2 + (6 : C) • coefficients N w 3 := by
    change N (N w) = (2 : C) • ((1/2 : C) • N (N w) - (1/2 : C) • N (N (N w))) +
      (6 : C) • ((1/6 : C) • N (N (N w)))
    module
  have he3 : N (N (N w)) = (6 : C) • coefficients N w 3 := by
    change N (N (N w)) = (6 : C) • ((1/6 : C) • N (N (N w)))
    module
  have hc : ∀ i : Fin 4, chain N w i ∈ S := by
    intro i
    fin_cases i
    · exact hp 0
    · change N w ∈ S
      rw [he1]
      exact S.add_mem (S.add_mem (hp 1) (hp 2)) (hp 3)
    · change N (N w) ∈ S
      rw [he2]
      exact S.add_mem (S.smul_mem 2 (hp 2)) (S.smul_mem 6 (hp 3))
    · change N (N (N w)) ∈ S
      rw [he3]
      exact S.smul_mem 6 (hp 3)
  have hspan : Submodule.span C (Set.range (chain N w)) = ⊤ :=
    (chain_independent N w h4 h3).span_eq_top_of_card_eq_finrank (by simpa using hdim.symm)
  have hle : Submodule.span C (Set.range (chain N w)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hc i
  rw [hspan] at hle
  exact top_unique hle

theorem curve_formula (t : C) :
    curve (coefficients N w) t = w + t • N w +
      (t*(t-1)/2) • N (N w) + (t*(t-1)*(t-2)/6) • N (N (N w)) := by
  simp [curve,Fin.sum_univ_succ,coefficients]
  module

theorem curve_zero : curve (coefficients N w) (0 : C) = w := by
  rw [curve_formula]
  simp

theorem curve_successor (h4 : N (N (N (N w))) = 0) (t : C) :
    curve (coefficients N w) (t+1) = curve (coefficients N w) t +
      N (curve (coefficients N w) t) := by
  simp only [curve_formula,map_add,map_smul,h4,smul_zero,add_zero]
  module

theorem curve_nat_power (u : V ≃ₗ[C] V) (hu : ∀ x : V, u x = x + N x)
    (h4 : N (N (N (N w))) = 0) (n : ℕ) :
    curve (coefficients N w) (n : C) = (u^n) w := by
  induction n with
  | zero => simpa using curve_zero N w
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,curve_successor N w h4,ih,pow_succ']
    exact (hu ((u^n) w)).symm

/-- A single available transvection axis cyclic for a regular unipotent
forces every vector to be a full transvection axis in dimension four. -/
theorem all_axes_of_cyclic_axis [FiniteDimensional C V] (hdim : Module.finrank C V = 4)
    (h4 : N (N (N (N w))) = 0) (h3 : N (N (N w)) ≠ 0)
    (B : LinearMap.BilinForm C V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (G : Subgroup (V ≃ₗ[C] V))
    (hG : ∀ e ∈ G, ∀ x y, B (e x) (e y) = B x y)
    (u : V ≃ₗ[C] V) (huG : u ∈ G) (hu : ∀ x : V, u x = x + N x)
    (hw : Axis B ha G w) (v : V) : Axis B ha G v := by
  apply all_axes_of_avoidance B ha G hn ?_ v
  apply avoidance_of_polynomial_axes B ha G hn (coefficients N w)
    (coefficients_span N w hdim h4 h3) (Set.range (Nat.cast : ℕ → C))
    (Set.infinite_range_of_injective Nat.cast_injective)
  rintro _ ⟨n,rfl⟩
  rw [curve_nat_power N w u hu h4]
  exact conjugate_axis B ha G (u^n) (G.pow_mem huG n) (hG _ (G.pow_mem huG n)) hw

theorem transitive_of_cyclic_axis [FiniteDimensional C V] (hdim : Module.finrank C V = 4)
    (h4 : N (N (N (N w))) = 0) (h3 : N (N (N w)) ≠ 0)
    (B : LinearMap.BilinForm C V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (G : Subgroup (V ≃ₗ[C] V))
    (hG : ∀ e ∈ G, ∀ x y, B (e x) (e y) = B x y)
    (u : V ≃ₗ[C] V) (huG : u ∈ G) (hu : ∀ x : V, u x = x + N x)
    (hw : Axis B ha G w) (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, e ∈ G ∧ e x = y :=
  transitive_of_all_axes B ha G hn
    (all_axes_of_cyclic_axis N w hdim h4 h3 B ha hn G hG u huG hu hw) x y hx hy

/-- The same cyclic-axis criterion gives the entire symplectic group,
using the proved elementary generation theorem. -/
theorem full_group_of_cyclic_axis [FiniteDimensional C V] (hdim : Module.finrank C V = 4)
    (h4 : N (N (N (N w))) = 0) (h3 : N (N (N w)) ≠ 0)
    (B : LinearMap.BilinForm C V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (G : Subgroup (V ≃ₗ[C] V))
    (hG : ∀ e ∈ G, ∀ x y, B (e x) (e y) = B x y)
    (u : V ≃ₗ[C] V) (huG : u ∈ G) (hu : ∀ x : V, u x = x + N x)
    (hw : Axis B ha G w) (e : V ≃ₗ[C] V)
    (he : ∀ x y, B (e x) (e y) = B x y) : e ∈ G :=
  SymplecticTransvectionGeneration.isometry_mem B ha hn G
    (all_axes_of_cyclic_axis N w hdim h4 h3 B ha hn G hG u huG hu hw) e he

end
end BinomialPowerSums.UnipotentCubicAxes
