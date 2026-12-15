import BinomialPowerSums.KatzCartanLift
import BinomialPowerSums.KatzIntegralEuler

/-! # Simultaneous vertical vector fields for integral Euler curvature

The failure of the Leibniz rule is an integral multiple of p. Hence the
family of all curvatures on functions defines a relative derivation into
the quotient by the error sequences. Lift it using projectivity, and then
impose the resulting congruences on the finite set of chart generators.
The product rule extends the assertion to the entire order.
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
set_option maxHeartbeats 780000
local notation "K" => RatFunc ℚ

variable {A : Type} [CommRing A] [Algebra K A] {s : Finset K} {t : Finset A}
  (L : Lift K A) {p : ℕ}

theorem product_error (hs : DifferentialOrder s) (hL : Stable s t L.P)
    (hp : p.Prime) {a b : A} (ha : a ∈ chart s t) (hb : b ∈ chart s t) :
    ∃ y ∈ chart s t, curvature (euler L.functions) p (a*b) -
      (a • curvature (euler L.functions) p b + b • curvature (euler L.functions) p a) = p • y := by
  obtain ⟨r,hr,h⟩ := prime_action_mod _ _ (· * ·) (euler_mul L) hp a b
    (chart s t).toSubring.toAddSubgroup
    (fun i j => (chart s t).mul_mem (euler_stable L hs hL ha i) (euler_stable L hs hL hb j))
  refine ⟨-r,neg_mem hr,?_⟩
  rw [curvature_apply,curvature_apply,curvature_apply,h,euler_mul,smul_eq_mul,smul_eq_mul,
    mul_sub,mul_sub,smul_neg,mul_comm b,mul_comm b]
  abel

private def discrepancies : A →+ (ℕ → A) where
  toFun x p := curvature (euler L.functions) p x
  map_zero' := funext fun _ => map_zero _
  map_add' a b := funext fun _ => map_add _ a b

private theorem discrepancy_modulo [Module.Projective A Ω[A⁄K]]
    (ht : Algebra.adjoin K (t : Set A) = ⊤) :
    ∃ V : ℕ → Derivation K A A, ∀ a : A, ∀ᶠ s : Finset K in atTop, DifferentialOrder s →
      ∀ p : ℕ, p.Prime → EulerRestricted s p →
        ∃ y ∈ chart s t, V p a - curvature (euler L.functions) p a = p • y := by
  have hb (a : K) : discrepancies L (algebraMap K A a) ∈ errors ht := by
    rw [error_iff]
    filter_upwards [eventually_ge_atTop ({a} : Finset K)] with s hs
    intro _ p _ he
    exact base_error L he t (Algebra.subset_adjoin (hs (Finset.mem_singleton_self a)))
  have hm (a b : A) : discrepancies L (a*b) -
      (a • discrepancies L b + b • discrepancies L a) ∈ errors ht := by
    rw [error_iff]
    filter_upwards [defined ht a,defined ht b,stable ht L.P L.onBase] with s ha hb hL
    intro hs p hp _
    exact product_error L hs (hL hs) hp ha hb
  obtain ⟨V,hV⟩ := lift_modulo (errors ht) (discrepancies L) hb hm
  exact ⟨fun p => (LinearMap.proj p : (ℕ → A) →ₗ[A] A).compDer V,
    fun a => (error_iff ht _).mp (hV a)⟩

/-- The vector field agrees with the Euler discrepancy modulo the ideal
p times the prescribed chart order. -/
def Vertical (s : Finset K) (t : Finset A) (p : ℕ) (V : Derivation K A A) : Prop :=
  ∀ a ∈ chart s t, ∃ y ∈ chart s t, V a - curvature (euler L.functions) p a = p • y

theorem Vertical.preserves {L : Lift K A} {V : Derivation K A A}
    (hV : Vertical L s t p V) (hs : DifferentialOrder s) (hL : Stable s t L.P) :
    ∀ a ∈ chart s t, V a ∈ chart s t := by
  intro a ha
  obtain ⟨y,hy,he⟩ := hV a ha
  rw [sub_eq_iff_eq_add.mp he,curvature_apply]
  exact add_mem ((chart s t).toSubring.toAddSubgroup.nsmul_mem hy p)
    (sub_mem (euler_stable L hs hL ha 1) (euler_stable L hs hL ha p))

/-- The field V p is independent of the order, and the lower bound on
admissible orders is independent of the prime. -/
theorem vertical_family [Module.Projective A Ω[A⁄K]]
    (ht : Algebra.adjoin K (t : Set A) = ⊤) :
    ∃ V : ℕ → Derivation K A A, ∀ᶠ s : Finset K in atTop, DifferentialOrder s →
      ∀ p : ℕ, p.Prime → EulerRestricted s p → Vertical L s t p (V p) := by
  obtain ⟨V,hV⟩ := discrepancy_modulo L ht
  refine ⟨V,?_⟩
  filter_upwards [(eventually_all_finset t).mpr (fun x _ => hV x),stable ht L.P L.onBase]
    with s h hL
  intro hs p hp he a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx hs p hp he
  | algebraMap c =>
    obtain ⟨r,hr,heq⟩ := base_error L he t c.prop
    refine ⟨-r,neg_mem hr,?_⟩
    change V p (algebraMap K A c.val) - curvature (euler L.functions) p (algebraMap K A c.val) = _
    rw [Derivation.map_algebraMap,zero_sub,heq,smul_neg]
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hxu⟩ := hx
    obtain ⟨v,hv,hyv⟩ := hy
    refine ⟨u+v,add_mem hu hv,?_⟩
    rw [map_add,map_add,add_sub_add_comm,hxu,hyv,smul_add]
  | mul x y hx hy hx' hy' =>
    obtain ⟨u,hu,hxu⟩ := hx'
    obtain ⟨v,hv,hyv⟩ := hy'
    obtain ⟨r,hr,hxy⟩ := product_error L hs (hL hs) hp hx hy
    refine ⟨x*v + y*u - r,sub_mem (add_mem (mul_mem hx hv) (mul_mem hy hu)) hr,?_⟩
    rw [Derivation.leibniz,sub_eq_iff_eq_add.mp hxy,smul_sub,smul_add,
      ← smul_eq_mul x v,← smul_eq_mul y u,smul_comm p x,smul_comm p y,← hxu,← hyv,
      smul_sub,smul_sub]
    abel

end
end BinomialPowerSums.KatzOrder
