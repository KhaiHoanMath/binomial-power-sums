import BinomialPowerSums.ComparisonPositivePole

/-!
# Integral partial fractions with moving poles

When products of distinct generators lie in the linear span of
the two factors and one, every polynomial reduces to a sum of
individual powers. Only the finitely many constants in the
multiplication formulas can introduce denominators, independently
of the exponents.
-/

namespace BinomialPowerSums.AffineComparison

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius Filter
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace PartialFractions

variable {A : Type} [CommRing A] [Algebra K A] {I : Type}


variable (v : I → A)

/-- The multiplication rule required of the coordinate and simple poles. -/
def PairFormula :=
  ∀ i j, ∃ a b c : K, i ≠ j → v i * v j = a • (1 : A) + b • v i + c • v j

/-- Integral linear combinations of powers of the generators. -/
inductive Reduced (p : ℕ) : A → Prop
  | one : Reduced p 1
  | pow (i : I) (n : ℕ) : Reduced p (v i ^ n)
  | add {a b : A} : Reduced p a → Reduced p b → Reduced p (a+b)
  | smul {c : K} {a : A} : Good p (baseMap c) → Reduced p a → Reduced p (c • a)

def Active (p : ℕ) (a : A) := ∀ b : A, Reduced v p b → Reduced v p (a*b)

variable {v} {p : ℕ} {a b : A}

theorem Active.one : Active v p 1 := fun b h => by rwa [one_mul]

theorem Active.reduced (ha : Active v p a) : Reduced v p a := by
  simpa only [mul_one] using ha 1 .one

theorem Active.add (ha : Active v p a) (hb : Active v p b) : Active v p (a+b) := by
  intro x hx
  rw [add_mul]
  exact .add (ha _ hx) (hb _ hx)

theorem Active.mul (ha : Active v p a) (hb : Active v p b) : Active v p (a*b) := by
  intro x hx
  rw [mul_assoc]
  exact ha _ (hb _ hx)

theorem Active.scalar {c : K} (hc : Good p (baseMap c)) : Active v p (algebraMap K A c) := by
  intro x hx
  rw [← Algebra.smul_def]
  exact .smul hc hx

theorem Active.zero [Fact p.Prime] : Active v p 0 := by
  simpa using (Active.scalar (v:=v) (p:=p) (Good.int 0))

theorem Active.neg [Fact p.Prime] (ha : Active v p a) : Active v p (-a) := by
  simpa using (Active.scalar (v:=v) (p:=p) (Good.int (-1))).mul ha

theorem Active.weight [Fact p.Prime] {s : Finset A} (hs : ∀ x ∈ s, Active v p x)
    {m : ℕ} (h : Weight s m a) : Active v p a := by
  induction h with
  | zero => exact .zero
  | one => exact .one
  | atom x h => exact hs x h
  | neg _ ih => exact .neg ih
  | add _ _ ih jh => exact .add ih jh
  | mul _ _ ih jh => exact .mul ih jh
  | raise _ _ ih => exact ih

private theorem active_generator
    (hp : ∀ i j, ∃ a b c : K, Good p (baseMap a) ∧ Good p (baseMap b) ∧
      Good p (baseMap c) ∧ (i ≠ j → v i * v j = a • (1 : A) + b • v i + c • v j))
    (i : I) : Active v p (v i) := by
  have hv : Reduced v p (v i) := by simpa only [pow_one] using Reduced.pow (v:=v) (p:=p) i 1
  intro x hx
  induction hx with
  | one => rwa [mul_one]
  | pow j n =>
    by_cases h : i = j
    · subst j
      rw [← pow_succ']
      exact .pow i _
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := hp i j
    induction n with
    | zero => rwa [pow_zero,mul_one]
    | succ n ih =>
      rw [pow_succ',← mul_assoc,he h,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
        smul_mul_assoc,one_mul,← pow_succ']
      exact .add (.add (.smul ha (.pow j n)) (.smul hb ih)) (.smul hc (.pow j (n+1)))
  | add _ _ ih jh =>
    rw [mul_add]
    exact .add ih jh
  | smul hc _ ih =>
    rw [mul_smul_comm]
    exact .smul hc ih

variable [Finite I] {P : ℕ → ℕ}

theorem eventually_active (hp : Primes P) (hv : PairFormula v)
    (hs : Algebra.adjoin K (Set.range v) = ⊤) (x : A) :
    ∀ᶠ n in atTop, Active v (P n) x := by
  have hx : x ∈ Algebra.adjoin K (Set.range v) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    choose a b c h using hv
    have ha := eventually_all.mpr fun i => eventually_all.mpr fun j => hp.rational (a i j)
    have hb := eventually_all.mpr fun i => eventually_all.mpr fun j => hp.rational (b i j)
    have hc := eventually_all.mpr fun i => eventually_all.mpr fun j => hp.rational (c i j)
    filter_upwards [ha,hb,hc] with n ha hb hc
    exact active_generator (fun i j => ⟨_,_,_,ha i j,hb i j,hc i j,h i j⟩) i
  | algebraMap a => exact (hp.rational a).mono fun _ h => Active.scalar h
  | add _ _ _ _ h g => exact (h.and g).mono fun _ h => h.1.add h.2
  | mul _ _ _ _ h g => exact (h.and g).mono fun _ h => h.1.mul h.2

end PartialFractions

end
end BinomialPowerSums.AffineComparison
