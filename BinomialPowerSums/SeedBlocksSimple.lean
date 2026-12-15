import BinomialPowerSums.DifferentialIdealQuotient
import BinomialPowerSums.DifferentialSolutionRingSimple
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Simple differential quotients in characteristic zero

A maximal proper differential ideal exists by Noetherianity. Its quotient
is a domain. We prove this using stability of the nilradical and of the
ideal of elements killed by a power of a fixed element.
-/

namespace BinomialPowerSums.DifferentialIdeal

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option maxHeartbeats 600000

def Simple (R : Type) [CommRing R] [Differential R] : Prop :=
  ∀ I : Ideal R, Stable I → I = ⊥ ∨ I = ⊤

variable {R : Type} [CommRing R] [Differential R] [Nontrivial R]

theorem maximal_quotient [IsNoetherianRing R] :
    ∃ (I : Ideal R) (h : Stable I), I ≠ ⊤ ∧
      letI := quotientDifferential I h
      Simple (R ⧸ I) := by
  let s : Set (Ideal R) := {I | Stable I ∧ I ≠ ⊤}
  have hs : s.Nonempty :=
    ⟨⊥,fun x hx => by rw [Ideal.mem_bot] at hx ⊢; rw [hx,map_zero],bot_ne_top⟩
  obtain ⟨I,⟨hI,hne⟩,hm⟩ := (IsNoetherian.wf (inferInstance : IsNoetherian R R)).has_min s hs
  refine ⟨I,hI,hne,?_⟩
  let := quotientDifferential I hI
  intro J hJ
  by_cases ht : J = ⊤
  · exact Or.inr ht
  have hc : Stable (Ideal.comap (Ideal.Quotient.mk I) J) := by
    intro x hx
    rw [Ideal.mem_comap,← quotient_derivative I hI]
    exact hJ _ hx
  have hle : I ≤ Ideal.comap (Ideal.Quotient.mk I) J := by
    intro x hx
    rw [Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  have he := hle.eq_of_not_lt (hm _ ⟨hc,fun h => ht (Ideal.comap_eq_top_iff.mp h)⟩)
  left
  apply le_bot_iff.mp
  intro y hy
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
  exact (show Ideal.comap (Ideal.Quotient.mk I) J ≤ I from he.ge) hy

omit [Nontrivial R] in
/-- Descend powers of x at the cost of two further derivatives as factors. -/
private theorem nil_step (x : R) (n m : ℕ) (h : x^(n+1) * x′^m = 0)
    (hu : IsUnit ((n+1 : ℕ) : R)) : x^n * x′^(m+2) = 0 := by
  have hd := congrArg Differential.deriv h
  rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow,map_zero] at hd
  simp only [Nat.succ_sub_one,smul_eq_mul,nsmul_eq_mul] at hd
  apply hu.mul_left_cancel
  rw [mul_zero]
  cases m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add,pow_zero,one_mul] at hd
    linear_combination x′ * hd
  | succ k =>
    simp only [Nat.succ_sub_one] at hd
    linear_combination x′ * hd - ((k+1 : ℕ) : R) * x′′ * h

variable {L : Type} [Field L] [CharZero L] [Algebra L R]
include L
omit [Nontrivial R] in
theorem nil_stable : Stable (nilradical R) := by
  intro x hx
  obtain ⟨m,hm⟩ := mem_nilradical.mp hx
  have aux (n : ℕ) : ∀ k, x^n * x′^k = 0 → IsNilpotent x′ := by
    induction n with
    | zero =>
      intro k hk
      exact ⟨k,by simpa using hk⟩
    | succ n ih =>
      intro k hk
      apply ih (k+2)
      apply nil_step x n k hk
      rw [← map_natCast (algebraMap L R)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).map _
  exact mem_nilradical.mpr (aux m 0 (by rw [hm,zero_mul]))

theorem Simple.domain (hs : Simple R) : IsDomain R := by
  have hrad : nilradical R = ⊥ := by
    rcases hs _ (nil_stable (L := L)) with h|h
    · exact h
    have h1 : (1:R) ∈ nilradical R := h.symm ▸ Submodule.mem_top
    obtain ⟨n,hn⟩ := mem_nilradical.mp h1
    exact (one_ne_zero ((one_pow n).symm.trans hn)).elim
  have hzero : NoZeroDivisors R := by
    constructor
    intro a b hab
    let J : Ideal R := {
      carrier := {x | ∃ n : ℕ, a^n * x = 0}
      zero_mem' := ⟨0,mul_zero _⟩
      add_mem' := by
        rintro x y ⟨m,hm⟩ ⟨n,hn⟩
        exact ⟨m+n,by rw [mul_add,pow_add,mul_assoc _ _ y,hn,mul_zero,add_zero,
          mul_comm (a^m),mul_assoc,hm,mul_zero]⟩
      smul_mem' := by
        rintro c x ⟨m,hm⟩
        exact ⟨m,by rw [smul_eq_mul,mul_left_comm,hm,mul_zero]⟩ }
    have hJ : Stable J := by
      rintro x ⟨m,hm⟩
      have hd := congrArg Differential.deriv hm
      rw [map_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hd
      exact ⟨m+m,by linear_combination a^m * hd - (a^m)′ * hm⟩
    rcases hs J hJ with h|h
    · have hb : b ∈ J := ⟨1,by rwa [pow_one]⟩
      exact Or.inr (Ideal.mem_bot.mp (h ▸ hb))
    have h1 : (1:R) ∈ J := h.symm ▸ Submodule.mem_top
    obtain ⟨n,hn⟩ := h1
    have ha : a ∈ nilradical R := mem_nilradical.mpr ⟨n,by rwa [mul_one] at hn⟩
    exact Or.inl (Ideal.mem_bot.mp (hrad ▸ ha))
  exact NoZeroDivisors.to_isDomain R

end
end BinomialPowerSums.DifferentialIdeal
