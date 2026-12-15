import BinomialPowerSums.SeedRamifiedDescent
import Mathlib.NumberTheory.Padics.PadicNorm

/-! # A coefficient test for vanishing of powers of Euler p-curvature

Work along any sequence of primes tending to infinity. For each fixed
rational vector and linear functional, test a single Laurent coefficient
at a time. This weak divisibility condition is inherited by horizontal
subquotients even in the absence of integral models for those subquotients.

Testing against the full rational dual of ℂ lets us use complex frame
entries without choosing a prime of a coefficient field.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

/-- A sequence of primes escaping every finite set. -/
structure Primes (P : ℕ → ℕ) : Prop where
  prime : ∀ i, (P i).Prime
  tends : Tendsto P atTop atTop

variable {P : ℕ → ℕ}

theorem Primes.unit (hp : Primes P) {a : ℚ} (ha : a ≠ 0) :
    ∀ᶠ i in atTop, padicNorm (P i) a = 1 := by
  filter_upwards [hp.tends.eventually (eventually_gt_atTop (a.num.natAbs + a.den))] with i hi
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  have hn : ¬ (P i : ℤ) ∣ a.num := by
    rw [Int.ofNat_dvd_left]
    have hnum : a.num ≠ 0 := by
      intro h
      exact ha (by simpa [h] using (Rat.num_div_den a).symm)
    exact fun hd => (not_le.mpr (by omega : a.num.natAbs < P i))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hnum) hd)
  have hd : ¬ P i ∣ a.den := fun h =>
    (not_le.mpr (by omega : a.den < P i)) (Nat.le_of_dvd a.den_pos h)
  rw [← Rat.num_div_den a, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr hn,
    (padicNorm.nat_eq_one_iff _).mpr hd, div_one]

/-- Eventual divisibility after each fixed rational projection. -/
def Small (P : ℕ → ℕ) (x : ℕ → ℂ) : Prop :=
  ∀ φ : ℂ →ₗ[ℚ] ℚ, ∀ᶠ i in atTop, padicNorm (P i) (φ (x i)) < 1

variable {x y : ℕ → ℂ}

theorem Small.zero : Small P (fun _ => 0) := by
  intro φ
  simp

theorem Small.add (hx : Small P x) (hy : Small P y) (hp : Primes P) :
    Small P (fun i => x i + y i) := by
  intro φ
  filter_upwards [hx φ,hy φ] with i hi hj
  let : Fact (P i).Prime := ⟨hp.prime i⟩
  rw [map_add]
  exact padicNorm.nonarchimedean.trans_lt (max_lt hi hj)

theorem Small.sum {ι : Type} (hp : Primes P) (s : Finset ι) {u : ι → ℕ → ℂ}
    (h : ∀ j, Small P (u j)) : Small P (fun i => ∑ j ∈ s, u j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Small.zero (P := P))
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih hp

theorem Small.mul_left (hx : Small P x) (a : ℂ) : Small P (fun i => a * x i) :=
  fun φ => hx (φ.comp (LinearMap.mul ℚ ℂ a))

theorem Small.eq_zero (hx : Small P x) (hp : Primes P) {c : ℂ}
    (hc : ∀ᶠ i in atTop, x i = c) : c = 0 := by
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  obtain ⟨i,hi,hci,hui⟩ := ((hx φ).and (hc.and (hp.unit hφ))).exists
  rw [hci,hui] at hi
  exact (lt_irrefl _) hi

/-- A Laurent series can multiply a family with a uniform pole bound
without disturbing coefficientwise smallness. -/
theorem Small.coeff_mul_left (hp : Primes P) {a : ℕ → L} {k : ℤ}
    (ha : ∀ i, Above (a i) k) (h : ∀ m, Small P (fun i => (a i).coeff m))
    (c : L) (m : ℤ) : Small P (fun i => (c * a i).coeff m) := by
  have hs : (Set.Ici k).IsPWO := Set.IsWF.isPWO bddBelow_Ici.wellFoundedOn_lt
  have ht (i) : (a i).support ⊆ Set.Ici k := by
    intro j hj
    exact le_of_not_gt fun hl => (show (a i).coeff j ≠ 0 from hj) (ha i j hl)
  simp only [HahnSeries.coeff_mul_right' hs (ht _)]
  exact Small.sum hp _ fun j => (h j.2).mul_left (c.coeff j.1)

variable {V W : Type} [AddCommGroup V] [Module QK V] [AddCommGroup W] [Module QK W]
  {D : Connection QK V} {G : Connection QK W} {b : ℕ}

/-- A lift of the negative of the p-curvature on the Euler derivation.
The choice of sign makes the leading action equal to the Euler residue. -/
def psi (D : Connection QK V) (p : ℕ) (v : V) : V :=
  shift D 0 v - (shift D 0)^[p] v

/-- Vanishing of a power along some unbounded sequence of primes,
tested on individual Laurent coefficients. -/
def CurvatureBound (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ P : ℕ → ℕ, Primes P ∧ ∀ (v : V) (f : V →ₗ[QK] QK) (m : ℤ),
    Small P (fun i => (baseMap (f ((psi D (P i))^[b] v))).coeff m)

theorem psi_horizontal {π : V →ₗ[QK] W} (hπ : D.Horizontal G π) (p : ℕ) :
    Function.Semiconj π (psi D p) (psi G p) := by
  have hs : Function.Semiconj π (shift D 0) (shift G 0) := by
    intro v
    simp only [shift,map_sub,map_smul,hπ _]
  intro v
  rw [psi,psi,map_sub,hs v,hs.iterate_right p v]

theorem CurvatureBound.subquotient (h : CurvatureBound D b) (hsub : G.IsSubquotientOf D) :
    CurvatureBound G b := by
  obtain ⟨P,hp,ht⟩ := h
  obtain ⟨S,hS,π,hπ,hsur⟩ := hsub
  obtain ⟨u,hu⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have he (v : S) : u (S.subtype v) = v := DFunLike.congr_fun hu v
  have hs : (D.restrict S hS).Horizontal D S.subtype := fun _ => rfl
  refine ⟨P,hp,?_⟩
  intro w f m
  obtain ⟨v,rfl⟩ := hsur w
  simpa only [LinearMap.comp_apply,← (psi_horizontal hs _).iterate_right b v,
    he,(psi_horizontal hπ _).iterate_right b v] using
    ht (S.subtype v) ((f.comp π).comp u) m

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
