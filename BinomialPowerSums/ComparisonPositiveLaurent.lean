import BinomialPowerSums.LaurentProductLogComparison
import Mathlib.FieldTheory.RatFunc.Basic

/-! # Integral pole reduction in a normal Laurent coordinate

For poles of order strictly below p² the principal-part contraction
costs at most one factor of p. The proof works with any p-local
integral form of the tangential coefficient modules. Neither the
dimension nor a basis of the modules enters the estimate.
-/

namespace BinomialPowerSums.AffineComparison.Logarithmic

open ProductLogResidue ProductLogResidue.Laurent
noncomputable section
local notation "QK" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An additive lattice closed under division by natural numbers
prime to p. No finite generation is assumed. -/
structure IntegralGroup (p : ℕ) (V : Type) [AddCommGroup V] [Module QK V] where
  group : AddSubgroup V
  divide : ∀ m : ℕ, ¬ p ∣ m → ∀ x ∈ group, (m : QK)⁻¹ • x ∈ group

variable {p N : ℕ} {V : Type} [AddCommGroup V] [Module QK V]

private theorem IntegralGroup.divide_small (L : IntegralGroup p V) (hp : p.Prime)
    (m : ℕ) (hm : 0 < m) (hm' : m < p^2) {x : V} (hx : x ∈ L.group) :
    p • ((m : QK)⁻¹ • x) ∈ L.group := by
  by_cases h : p ∣ m
  · obtain ⟨k,rfl⟩ := h
    have hk : ¬ p ∣ k := by
      intro hk
      have hle := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hm) hk
      rw [sq] at hm'
      exact hm'.not_ge (Nat.mul_le_mul_left p hle)
    have hne : (p : QK) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [← Nat.cast_smul_eq_nsmul QK,smul_smul,Nat.cast_mul,mul_inv,
      ← mul_assoc,mul_inv_cancel₀ hne,one_mul]
    exact L.divide k hk _ hx
  · exact L.group.nsmul_mem (L.divide m h _ hx) _

theorem IntegralGroup.divide_negative (L : IntegralGroup p V) (hp : p.Prime)
    (n : ℤ) (hn : n < 0) (hm : -(N : ℤ) ≤ n) (hN : N < p^2) {x : V}
    (hx : x ∈ L.group) : p • ((n : QK)⁻¹ • x) ∈ L.group := by
  have he : (n : QK) = -(n.natAbs : QK) := by
    exact_mod_cast (show n = -(n.natAbs : ℤ) by omega)
  rw [he,inv_neg,neg_smul,smul_neg]
  exact L.group.neg_mem (L.divide_small hp n.natAbs (by omega) (by omega) hx)

variable (Ω : ℤ → Type) [∀ q, AddCommGroup (Ω q)] [∀ q, Module QK (Ω q)]
    (d : ∀ q, Ω q →ₗ[QK] Ω (q+1))
    (L : ∀ q, IntegralGroup p (Ω q))

/-- An integral Laurent form with pole orders bounded by N. -/
def Bounded (N : ℕ) (q : ℤ) (w : LForms Ω q) : Prop :=
  ∀ n : ℤ, w.1 n ∈ (L (q+1)).group ∧ w.2 n ∈ (L q).group ∧
    (n < -(N : ℤ) → w.1 n = 0 ∧ w.2 n = 0)

/-- A form extending logarithmically across the boundary. -/
def Log (q : ℤ) (w : LForms Ω q) : Prop :=
  ∃ t, includeLog (K := QK) Ω q t = w

/-- The integral primitive has no larger principal part. -/
theorem bounded_homotopy (hp : p.Prime) (hN : N < p^2)
    (q : ℤ) (w : LForms Ω (q+1)) (hw : Bounded Ω L N (q+1) w) :
    Bounded Ω L N q (p • homotopy (K := QK) Ω q w) := by
  intro n
  change p • ((if n < 0 then (n : QK)⁻¹ else 0) • w.2 n) ∈ (L (q+1)).group ∧
    p • (0 : Ω q) ∈ (L q).group ∧
    (n < -(N : ℤ) → p • ((if n < 0 then (n : QK)⁻¹ else 0) • w.2 n) = 0 ∧ p • (0 : Ω q) = 0)
  rw [smul_zero]
  refine ⟨?_,(L q).group.zero_mem,fun hn => ?_⟩
  · split
    · rename_i hn
      by_cases h : n < -(N : ℤ)
      · rw [((hw n).2.2 h).2,smul_zero,smul_zero]
        exact (L (q+1)).group.zero_mem
      · exact (L (q+1)).divide_negative hp n hn (le_of_not_gt h) hN (hw n).2.1
    · rw [zero_smul,smul_zero]
      exact (L (q+1)).group.zero_mem
  · rw [((hw n).2.2 hn).2,smul_zero,smul_zero]
    exact ⟨rfl,rfl⟩

/-- A cocycle modulo logarithmic forms becomes logarithmic after a
single integral homotopy step. -/
theorem strip (q : ℤ) (w : LForms Ω (q+1))
    (hd : Log Ω (q+1+1) (openD Ω d (q+1) w)) (m : ℕ) :
    Log Ω (q+1) (m • w - openD Ω d q (m • homotopy (K := QK) Ω q w)) := by
  obtain ⟨t,ht⟩ := hd
  have hh := homotopy_identity Ω d q w
  rw [← ht,homotopy_includeLog,add_zero] at hh
  refine ⟨m • projectLog (K := QK) Ω (q+1) w,?_⟩
  rw [map_nsmul,map_nsmul,hh,smul_sub,sub_sub_cancel]

/-- In vertical degree zero no denominator is needed. -/
theorem strip_zero (q : ℤ) (w : LForms Ω (q+1))
    (h₀ : Subsingleton (Ω (q+1))) (hd : Log Ω (q+1+1) (openD Ω d (q+1) w)) :
    Log Ω (q+1) w := by
  have he : homotopy (K := QK) Ω q w = 0 := by
    apply Prod.ext
    · ext n
      exact Subsingleton.elim _ _
    · rfl
  simpa only [one_smul,he,map_zero,sub_zero] using strip Ω d q w hd 1

end
end BinomialPowerSums.AffineComparison.Logarithmic
