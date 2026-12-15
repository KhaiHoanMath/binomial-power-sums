import BinomialPowerSums.ComparisonPositivePole

/-! # A filtration from one fixed affine embedding

The lower bound can be stated with any prescribed generators of A over
ℚ(z). At a prime p allow scalars with p-integral Laurent coefficients,
and count only the degree in the chosen affine coordinates. All the
integral polynomials used for Taylor representatives are contained in
this filtration with at most a fixed linear change of scale.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
open QuarticJet QuarticJet.Frobenius UniversalExterior KaehlerDifferential Filter

variable {p m n k : ℕ} {s t : Finset A} {x y : A}

/-- Polynomials in the coordinates t of total degree at most m over
the ring of rational functions with p-integral Laurent coefficients. -/
inductive PolynomialAt (p : ℕ) (t : Finset A) : ℕ → A → Prop
  | scalar (a : K) (ha : Good p (baseMap a)) : PolynomialAt p t 0 (algebraMap K A a)
  | coordinate (x : A) (hx : x ∈ t) : PolynomialAt p t 1 x
  | add {m : ℕ} {x y : A} (hx : PolynomialAt p t m x) (hy : PolynomialAt p t m y) :
      PolynomialAt p t m (x+y)
  | mul {m n : ℕ} {x y : A} (hx : PolynomialAt p t m x) (hy : PolynomialAt p t n y) :
      PolynomialAt p t (m+n) (x*y)
  | raise {m n : ℕ} {x : A} (h : m ≤ n) (hx : PolynomialAt p t m x) : PolynomialAt p t n x

theorem PolynomialAt.one [Fact p.Prime] (t : Finset A) : PolynomialAt p t 0 (1 : A) := by
  have h := PolynomialAt.scalar (A := A) (p := p) (t := t) 1
    (by simpa using Good.int (p := p) 1)
  rwa [map_one] at h

theorem PolynomialAt.neg [Fact p.Prime] (hx : PolynomialAt p t m x) :
    PolynomialAt p t m (-x) := by
  have h := (PolynomialAt.scalar (p := p) (t := t) (-1)
    (by simpa using Good.int (p := p) (-1))).mul hx
  rwa [zero_add,map_neg,map_one,neg_one_mul] at h

theorem PolynomialAt.of_weight [Fact p.Prime] {c : ℕ}
    (hs : ∀ a ∈ s, PolynomialAt p t c a) (hx : Weight s m x) :
    PolynomialAt p t (c*m) x := by
  induction hx with
  | zero n =>
    have h := PolynomialAt.scalar (A := A) (p := p) (t := t) 0
      (by simpa using Good.int (p := p) 0)
    rw [map_zero] at h
    exact .raise (Nat.zero_le _) h
  | one => rw [mul_zero]; exact .one _
  | atom x hx => rw [mul_one]; exact hs x hx
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | mul _ _ ih jh => rw [mul_add]; exact ih.mul jh
  | raise h _ ih => exact .raise (Nat.mul_le_mul_left c h) ih

private theorem coefficient (a : K) :
    ∀ᶠ p in atTop, Nat.Prime p → Good p (baseMap a) := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose P hP hprime hbad using h
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  obtain ⟨i,hi⟩ := (hp.rational a).exists
  exact hbad i hi

theorem PolynomialAt.eventual (hx : x ∈ Algebra.adjoin K (t : Set A)) :
    ∃ c, ∀ᶠ p in atTop, Nat.Prime p → PolynomialAt p t c x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,Eventually.of_forall fun _ _ => .coordinate x hx⟩
  | algebraMap a =>
    refine ⟨0,?_⟩
    filter_upwards [coefficient a] with p hp h
    exact .scalar _ (hp h)
  | add x y _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    refine ⟨d+e,?_⟩
    filter_upwards [hd,he] with p hd he hp
    exact .add (.raise (by omega) (hd hp)) (.raise (by omega) (he hp))
  | mul x y _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    refine ⟨d+e,?_⟩
    filter_upwards [hd,he] with p hd he hp
    exact (hd hp).mul (he hp)

theorem PolynomialAt.uniform (ht : Algebra.adjoin K (t : Set A) = ⊤) (s : Finset A) :
    ∃ c, ∀ᶠ p in atTop, Nat.Prime p → ∀ x ∈ s, PolynomialAt p t c x := by
  choose c hc using fun x : s => PolynomialAt.eventual (t := t)
    (x := x.val) (by rw [ht]; trivial)
  refine ⟨Finset.univ.sup c,?_⟩
  filter_upwards [eventually_all.mpr hc] with p hp h x hx
  exact .raise (Finset.le_sup (f := c) (Finset.mem_univ ⟨x,hx⟩)) (hp ⟨x,hx⟩ h)

end
end BinomialPowerSums.AffineComparison
