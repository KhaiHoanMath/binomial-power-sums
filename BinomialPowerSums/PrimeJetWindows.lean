import BinomialPowerSums.OrdinaryDenominators
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! # Arithmetic windows for the coefficients of formal series

At a large prime `p` we look near an index `m`. The first two thirds
of the interval have integral coefficients at `p`. Beyond that point
a denominator exponent up to `k` is allowed. For every fixed extra
length `d` this condition is stable under products when `3*d < m`.
At most one factor of a contributing product can have a denominator
divisible by `p`.

We use rational-linear projections of the complex coefficients. This
allows arbitrary complex constants in an algebraic relation.
-/

namespace BinomialPowerSums.PrimeJet

open PowerSeries Filter Finset
open scoped PowerSeries
noncomputable section

theorem den_zero_of_lt {p : ℕ} {x : ℚ} (h : x.den < p) : denExponent p x = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ h.not_ge (Nat.le_of_dvd x.den_pos hd))

theorem den_mul (p : ℕ) (x y : ℚ) :
    denExponent p (x*y) ≤ denExponent p x + denExponent p y := by
  simpa only [denExponent, Nat.factorization_mul x.den_nz y.den_nz, Finsupp.add_apply] using
    ord_mono (x*y).den_nz (mul_ne_zero x.den_nz y.den_nz) (Rat.mul_den_dvd x y) p

theorem den_add (p : ℕ) (x y : ℚ) :
    denExponent p (x+y) ≤ max (denExponent p x) (denExponent p y) := by
  simpa [denExponent, Nat.factorization_lcm x.den_nz y.den_nz] using
    ord_mono (x+y).den_nz (Nat.lcm_ne_zero x.den_nz y.den_nz) (Rat.add_den_dvd_lcm x y) p

theorem den_sum {ι : Type*} (p k : ℕ) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, denExponent p (f i) ≤ k) : denExponent p (∑ i ∈ s, f i) ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [denExponent]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (den_add _ _ _).trans (max_le (h _ (mem_insert_self a s))
      (ih fun i hi ↦ h i (mem_insert_of_mem hi)))

def allowance (m k i : ℕ) := if 3*i ≤ 2*m then 0 else k

/-- The ring of rational series satisfying the bound at a single prime. -/
def window (p m k d : ℕ) (hd : 3*d < m) : Subring ℚ⟦X⟧ where
  carrier := {f | ∀ i ≤ m + d, denExponent p (coeff i f) ≤ allowance m k i}
  one_mem' := by
    intro i _
    rw [coeff_one]
    split <;> simp [denExponent]
  zero_mem' := by intro i _; simp [denExponent]
  neg_mem' := by
    intro x hx i hi
    simpa [denExponent] using hx i hi
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add]
    exact (den_add p _ _).trans (max_le (hx i hi) (hy i hi))
  mul_mem' := by
    intro x y hx hy i hi
    rw [coeff_mul]
    apply den_sum
    rintro ⟨a,b⟩ hab
    have he : a+b = i := mem_antidiagonal.mp hab
    exact (den_mul p _ _).trans ((Nat.add_le_add (hx a (by omega)) (hy b (by omega))).trans
      (by unfold allowance; split_ifs <;> omega))

/-- Series satisfying the window bounds for all fixed extra lengths. -/
def rationalRing (M : ℕ → ℕ) (k : ℕ) : Subring ℚ⟦X⟧ where
  carrier := {f | ∀ d, ∀ᶠ p : ℕ in atTop,
    p.Prime → ∀ hd : 3*d < M p, f ∈ window p (M p) k d hd}
  one_mem' := by
    intro d
    exact Eventually.of_forall (fun p _ hd ↦ (window p (M p) k d hd).one_mem)
  zero_mem' := by
    intro d
    exact Eventually.of_forall (fun p _ hd ↦ (window p (M p) k d hd).zero_mem)
  neg_mem' := by
    intro f hf d
    filter_upwards [hf d] with p hp h hd
    exact (window p (M p) k d hd).neg_mem (hp h hd)
  add_mem' := by
    intro f g hf hg d
    filter_upwards [hf d, hg d] with p hp hq h hd
    exact (window p (M p) k d hd).add_mem (hp h hd) (hq h hd)
  mul_mem' := by
    intro f g hf hg d
    filter_upwards [hf d, hg d] with p hp hq h hd
    exact (window p (M p) k d hd).mul_mem (hp h hd) (hq h hd)

theorem of_integral (M : ℕ → ℕ) (k : ℕ) (f : ℚ⟦X⟧)
    (hf : ∀ n, ∃ z : ℤ, coeff n f = z) : f ∈ rationalRing M k := by
  intro d
  filter_upwards with p _ hd i _
  obtain ⟨z, hz⟩ := hf i
  simp [hz, denExponent]

def liftQ : ℚ⟦X⟧ →+* ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ)

@[simp] theorem coeff_liftQ (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (liftQ f) = ((coeff n f : ℚ) : ℂ) := by simp [liftQ]

def project (φ : Module.Dual ℚ ℂ) : ℂ⟦X⟧ →+ ℚ⟦X⟧ where
  toFun f := mk (fun n ↦ φ (coeff n f))
  map_add' := by intro f g; ext n; simp
  map_zero' := by ext n; simp

@[simp] theorem coeff_project (φ : Module.Dual ℚ ℂ) (f : ℂ⟦X⟧) (n : ℕ) :
    coeff n (project φ f) = φ (coeff n f) := by
  change coeff n (mk (fun i ↦ φ (coeff i f))) = _
  rw [coeff_mk]

theorem proj_mul (φ : Module.Dual ℚ ℂ) (a : ℂ⟦X⟧) (b : ℚ⟦X⟧) :
    project φ (a * liftQ b) = project φ a * b := by
  ext n
  rw [coeff_project, coeff_mul, coeff_mul, map_sum]
  apply sum_congr rfl
  rintro ⟨i, j⟩ _
  rw [coeff_project, coeff_liftQ]
  simpa [Algebra.smul_def, mul_comm] using φ.map_smul (coeff j b) (coeff i a)

/-- Extension of the coefficient ring by all complex constants. -/
def coefficientRing (M : ℕ → ℕ) (k : ℕ) : Subalgebra ℂ ℂ⟦X⟧ :=
  Algebra.adjoin ℂ ((rationalRing M k).map liftQ : Set ℂ⟦X⟧)

variable {M : ℕ → ℕ} {k : ℕ}

theorem lift_mem {f : ℚ⟦X⟧} (hf : f ∈ rationalRing M k) :
    liftQ f ∈ coefficientRing M k :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem project_mem {a : ℂ⟦X⟧} (ha : a ∈ coefficientRing M k) (φ : Module.Dual ℚ ℂ) :
    project φ a ∈ rationalRing M k := by
  let S := (rationalRing M k).map liftQ
  change a ∈ (Algebra.adjoin ℂ (S : Set ℂ⟦X⟧)).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  have hS : Submonoid.closure (S : Set ℂ⟦X⟧) ≤ S.toSubmonoid :=
    Submonoid.closure_le.mpr (fun _ h ↦ h)
  induction ha using Submodule.span_induction generalizing φ with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := (show x ∈ S from hS hx)
    have h : project φ (liftQ b) = (φ 1) • b := by
      ext n
      rw [coeff_project, coeff_liftQ, coeff_smul]
      simpa [Algebra.smul_def, mul_comm] using φ.map_smul (coeff n b) (1 : ℂ)
    rw [h]
    intro d
    filter_upwards [hb d, eventually_gt_atTop (φ 1).den] with p hp hq hprime hd i hi
    rw [coeff_smul, smul_eq_mul]
    refine (den_mul _ _ _).trans ?_
    rw [den_zero_of_lt hq, zero_add]
    exact hp hprime hd i hi
  | zero => simpa only [map_zero] using (rationalRing M k).zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (rationalRing M k).add_mem (hx φ) (hy φ)
  | smul c x _ hx =>
    have h : project φ (c • x) = project (φ.comp (LinearMap.mulLeft ℚ c)) x := by
      ext n
      rw [coeff_project, coeff_project, coeff_smul]
      rfl
    rw [h]
    exact hx _

end
end BinomialPowerSums.PrimeJet
