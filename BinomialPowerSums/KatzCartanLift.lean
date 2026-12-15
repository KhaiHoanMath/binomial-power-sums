import BinomialPowerSums.KatzOrderBasic
import BinomialPowerSums.GeometricDegreeOne
import Mathlib.Algebra.Module.Projective

/-! # Lifting a whole family of relative derivations at once

For a fixed affine chart, use the quotient of the module of sequences by
the submodule of sequences that are divisible by p over every sufficiently
large admissible order. The latter is an A-submodule because any individual
element of A belongs to every sufficiently large chart order. This lets
the projectivity of the *rational* cotangent module lift a family of
derivations simultaneously, without a choice of integral cotangent basis.
-/

namespace BinomialPowerSums.KatzOrder
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open KaehlerLie KaehlerDifferential Filter
open scoped Differential KaehlerDifferential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

section Lifting
variable {F A M : Type} [Field F] [CommRing A] [Algebra F A] [AddCommGroup M] [Module A M]
    [Module F M] [IsScalarTower F A M] [Module.Projective A Ω[A⁄F]]

/-- An additive map whose derivation defects land in J lifts modulo J
to a genuine relative derivation, provided Ω is projective. -/
theorem lift_modulo (J : Submodule A M) (f : A →+ M)
    (hb : ∀ c : F, f (algebraMap F A c) ∈ J)
    (hm : ∀ a b, f (a*b) - (a • f b + b • f a) ∈ J) :
    ∃ V : Derivation F A M, ∀ a, V a - f a ∈ J := by
  have h (a b : A) : J.mkQ (f (a*b)) = a • J.mkQ (f b) + b • J.mkQ (f a) := by
    rw [← map_smul J.mkQ,← map_smul J.mkQ,← map_add J.mkQ]
    exact (Submodule.Quotient.eq J).mpr (hm a b)
  let δ : Derivation F A (M ⧸ J) := Derivation.mk'
    { toFun := fun a => J.mkQ (f a)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun c x => by
        change J.mkQ (f (c • x)) = c • J.mkQ (f x)
        have hz : J.mkQ (f (algebraMap F A c)) = 0 :=
          (Submodule.Quotient.mk_eq_zero J).mpr (hb c)
        rw [Algebra.smul_def,h,hz,smul_zero,add_zero,IsScalarTower.algebraMap_smul] } h
  obtain ⟨g,hg⟩ := Module.projective_lifting_property J.mkQ δ.liftKaehlerDifferential
    J.mkQ_surjective
  refine ⟨g.compDer (D F A), ?_⟩
  intro a
  apply (Submodule.Quotient.eq J).mp
  change (J.mkQ.comp g) (D F A a) = J.mkQ (f a)
  rw [hg,Derivation.liftKaehlerDifferential_comp_D]
  rfl

end Lifting

local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
variable {A : Type} [CommRing A] [Algebra K A] {s : Finset K} {t : Finset A}
  (L : Lift K A)

/-- Restrictedness of the scalar Euler operator over the chosen order. -/
def EulerRestricted (s : Finset K) (p : ℕ) : Prop :=
  ∀ a ∈ orderRing s, ∃ y ∈ orderRing s, scalarEuler a - scalarEuler^[p] a = p • y

/-- Error sequences for the family of all admissible orders and primes. -/
def errors (ht : Algebra.adjoin K (t : Set A) = ⊤) : Submodule A (ℕ → A) where
  carrier := {f | ∀ᶠ s : Finset K in atTop, DifferentialOrder s →
    ∀ p : ℕ, p.Prime → EulerRestricted s p → ∃ y ∈ chart s t, f p = p • y}
  zero_mem' := Eventually.of_forall fun _ _ _ _ _ => ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg] with s hf hg
    intro hs p hp he
    obtain ⟨x,hx,hfx⟩ := hf hs p hp he
    obtain ⟨y,hy,hgy⟩ := hg hs p hp he
    exact ⟨x+y,add_mem hx hy, by rw [Pi.add_apply,hfx,hgy,smul_add]⟩
  smul_mem' := by
    intro a f hf
    filter_upwards [defined ht a,hf] with s ha hf
    intro hs p hp he
    obtain ⟨x,hx,hfx⟩ := hf hs p hp he
    refine ⟨a*x,mul_mem ha hx,?_⟩
    rw [Pi.smul_apply,hfx,smul_comm a p,smul_eq_mul]

theorem error_iff (ht : Algebra.adjoin K (t : Set A) = ⊤) (f : ℕ → A) :
    f ∈ errors ht ↔ ∀ᶠ s : Finset K in atTop, DifferentialOrder s →
      ∀ p : ℕ, p.Prime → EulerRestricted s p → ∃ y ∈ chart s t, f p = p • y := Iff.rfl

theorem euler_eq_smul {V : Type} [AddCommGroup V] [Module K V]
    (D : Connection K V) (x : V) : euler D x = z • D.deriv x := by
  simp [euler,GeometricObstruction.shift]

theorem euler_functions (a : A) : euler L.functions a = algebraMap K A z * L.P a := by
  rw [euler_eq_smul,Algebra.smul_def]
  rfl

theorem euler_stable (hs : DifferentialOrder s) (hL : Stable s t L.P)
    {a : A} (ha : a ∈ chart s t) (i : ℕ) :
    (euler L.functions)^[i] a ∈ chart s t := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    rw [Function.iterate_succ_apply',euler_functions]
    exact mul_mem (scalar hs.1) (hL _ ih)

theorem euler_mul (x y : A) :
    euler L.functions (x*y) = euler L.functions x * y + x * euler L.functions y := by
  rw [euler_functions,euler_functions,euler_functions,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem base_error {p : ℕ} (he : EulerRestricted s p) (t : Finset A)
    {a : K} (ha : a ∈ orderRing s) :
    ∃ y ∈ chart s t, curvature (euler L.functions) p (algebraMap K A a) = p • y := by
  have h : Function.Semiconj (algebraMap K A) scalarEuler (euler L.functions) := by
    intro c
    rw [euler_functions,L.onBase,← map_mul]
    rfl
  obtain ⟨x,hx,heq⟩ := he a ha
  refine ⟨_,scalar hx,?_⟩
  rw [curvature_apply,← h a,← h.iterate_right p a,← map_sub,heq,map_nsmul]

end
end BinomialPowerSums.KatzOrder
