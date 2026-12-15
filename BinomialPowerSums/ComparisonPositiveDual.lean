import BinomialPowerSums.ComparisonPositiveCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Detecting maximal Taylor denominators with one functional

For a simple differential module every nonzero fixed functional detects
the obstruction. One finite set of vectors works simultaneously at
all sufficiently large primes and at every order under consideration.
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
local notation "z" => (RatFunc.X : QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {p b j r n : ℕ} {P : ℕ → ℕ}

theorem taylor_euler (D : Connection QK V) (x : V) (n : ℕ) :
    taylor D (euler D x) n = euler D (taylor D x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n+1 : ℕ) : QK) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply smul_right_injective V h
    dsimp only
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← map_nsmul]
    have he : ∀ y : V, (n+1 : ℕ) • taylor D y (n+1) =
        euler D (taylor D y n) - n • taylor D y n :=
      fun y => by rw [euler_taylor,add_sub_cancel_left]
    rw [he,he,ih,map_sub,map_nsmul]

private theorem rational_eventual (a : QK) :
    ∀ᶠ p in atTop, ∀ hp : Nat.Prime p, letI : Fact p.Prime := ⟨hp⟩; Good p (baseMap a) := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose P hP hprime hbad using hh
  have hp : Primes P := ⟨hprime,tendsto_atTop_mono hP tendsto_id⟩
  obtain ⟨i,hi⟩ := (hp.rational a).exists
  exact hbad i hi

/-- Euler action on a linear functional. -/
def eulerDual (D : Connection QK V) (f : Module.Dual QK V) : Module.Dual QK V where
  toFun x := scalarEuler (f x) - f (euler D x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' a x := by
    simp only [euler_action,map_smul,map_add,smul_eq_mul,RingHom.id_apply,scalarEuler,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,Derivation.leibniz]
    ring

private def observed (D : Connection QK V) (g : Module.Dual QK V) :
    Submodule QK (Module.Dual QK V) where
  carrier := {f | ∀ x, ∃ s : Finset V, ∀ᶠ p in atTop, ∀ hp : Nat.Prime p,
    letI : Fact p.Prime := ⟨hp⟩; ∀ n m : ℕ,
      (∀ y ∈ s, Good p (baseMap (g (m • taylor D y n)))) →
        Good p (baseMap (f (m • taylor D x n)))}
  zero_mem' := by
    intro x
    refine ⟨∅,Eventually.of_forall (fun p hp n m _ => ?_)⟩
    let : Fact p.Prime := ⟨hp⟩
    simpa using (Good.int (p := p) 0)
  add_mem' := by
    intro f f' hf hf' x
    classical
    obtain ⟨s,hs⟩ := hf x
    obtain ⟨t,ht⟩ := hf' x
    refine ⟨s ∪ t,?_⟩
    filter_upwards [hs,ht] with p hs ht hp n m h
    let : Fact p.Prime := ⟨hp⟩
    rw [LinearMap.add_apply,map_add]
    exact (hs hp n m (fun y hy => h y (Finset.mem_union_left _ hy))).add
      (ht hp n m (fun y hy => h y (Finset.mem_union_right _ hy)))
  smul_mem' := by
    intro a f hf x
    obtain ⟨s,hs⟩ := hf x
    refine ⟨s,?_⟩
    filter_upwards [hs,rational_eventual a] with p hs ha hp n m h
    let : Fact p.Prime := ⟨hp⟩
    rw [LinearMap.smul_apply,smul_eq_mul,map_mul]
    exact (ha hp).mul (hs hp n m h)

private theorem observed_closed (g : Module.Dual QK V) {f : Module.Dual QK V}
    (hf : f ∈ observed D g) : eulerDual D f ∈ observed D g := by
  classical
  intro x
  obtain ⟨s,hs⟩ := hf x
  obtain ⟨t,ht⟩ := hf (euler D x)
  refine ⟨s ∪ t,?_⟩
  filter_upwards [hs,ht] with p hs ht hp n m h
  let : Fact p.Prime := ⟨hp⟩
  have h₁ := hs hp n m (fun y hy => h y (Finset.mem_union_left _ hy))
  have h₂ := ht hp n m (fun y hy => h y (Finset.mem_union_right _ hy))
  change Good p (baseMap (scalarEuler _ - f (euler D (m • taylor D x n))))
  rw [map_sub,map_nsmul (euler D),← taylor_euler]
  exact (h₁.euler 1).sub h₂

private theorem observed_top [FiniteDimensional QK V] (hs : D.Simple)
    {g : Module.Dual QK V} (hg : g ≠ 0) : observed D g = ⊤ := by
  let S := observed D g
  have hm : g ∈ S := fun x => ⟨{x},Eventually.of_forall fun _ _ _ _ h =>
    h x (Finset.mem_singleton_self x)⟩
  have h : D.Stable S.dualCoannihilator := by
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx ⊢
    intro f hf
    have h₁ := hx (eulerDual D f) (observed_closed g hf)
    change scalarEuler (f x) - f (shift D 0 x) = 0 at h₁
    rw [hx f hf,map_zero,shift,Rat.cast_zero,zero_smul,sub_zero,map_smul,smul_eq_mul,
      zero_sub,neg_eq_zero] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left RatFunc.X_ne_zero
  rcases hs.2 _ h with h|h
  · change S = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),h,
      Submodule.dualAnnihilator_bot]
  · exact (hg (LinearMap.ext fun x => (Submodule.mem_dualCoannihilator x).mp
      (show x ∈ S.dualCoannihilator by rw [h]; trivial) g hm)).elim

/-- On a finite simple differential module every nonzero observation
detects the matrix test, uniformly over all orders and multipliers. -/
theorem single_observation (B : Module.Basis ι QK V) (hs : D.Simple)
    {g : Module.Dual QK V} (hg : g ≠ 0) :
    ∃ s : Finset V, ∀ᶠ p in atTop, ∀ hp : Nat.Prime p,
      letI : Fact p.Prime := ⟨hp⟩; ∀ n m : ℕ,
        (∀ y ∈ s, Good p (baseMap (g (m • taylor D y n)))) →
          ∀ i, m • taylor D (B i) n ∈ basisLattice B p := by
  classical
  let := Module.Finite.of_basis B
  have h (i : ι × ι) : B.coord i.2 ∈ observed D g := by rw [observed_top hs hg]; trivial
  choose s ht using fun i => h i (B i.1)
  refine ⟨Finset.univ.biUnion s,?_⟩
  filter_upwards [eventually_all.mpr ht] with p hp hprime n m htest i j
  exact hp (i,j) hprime n m (fun y hy =>
    htest y (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hy⟩))


end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
