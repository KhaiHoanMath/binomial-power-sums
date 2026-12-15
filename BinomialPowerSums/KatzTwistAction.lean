import BinomialPowerSums.KatzTwistBasic
import BinomialPowerSums.KatzCoherentAction

/-!
# Action of the projective coordinate ring on a twist

Multiplying by a degree-zero Laurent monomial acts on exponent vectors
by translation. This is natural for restriction of coordinate opens.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type} [LinearOrder σ] [Fintype σ] {R : Type} [CommRing R] {d : ℤ}
  {s t : Finset σ} {a b w : σ → ℤ}

open KatzCoherent

omit [LinearOrder σ] in
theorem Allowed.add (hw : Allowed d s w) (ha : Admissible s a) :
    Allowed d s (w + a) := by
  refine ⟨hw.1,?_,fun i hi => ?_⟩
  · simp only [Pi.add_apply,sum_add_distrib,hw.2.1,ha.1,add_zero]
  · by_contra hn
    exact not_lt.mpr (add_nonneg (le_of_not_gt (mt (hw.2.2 i) hn)) (ha.2 i hn)) hi

def shift (a : σ → ℤ) : (σ → ℤ) ≃ (σ → ℤ) :=
  ⟨fun w => w + a, fun w => w - a, fun _ => add_sub_cancel_right .., fun _ => sub_add_cancel ..⟩

def translate (R : Type) [CommRing R] (a : σ → ℤ) :
    ((σ → ℤ) →₀ R) ≃ₗ[R] ((σ → ℤ) →₀ R) :=
  Finsupp.mapDomain.linearEquiv R R (shift a)

omit [LinearOrder σ] [Fintype σ] in
theorem translate_apply (x : (σ → ℤ) →₀ R) (a w : σ → ℤ) :
    translate R a x w = x (w-a) :=
  Finsupp.mapDomain_equiv_apply (f := shift a) x w

omit [LinearOrder σ] in
theorem translate_mem (x : chart R d s) (ha : Admissible s a) :
    translate R a x.val ∈ chart R d s := by
  intro w hw
  rw [translate_apply]
  exact x.prop _ (fun hx => hw (by simpa only [sub_add_cancel] using hx.add ha))

open Classical in
def twistMap (R : Type) [CommRing R] (d : ℤ) (s : Finset σ) (a : σ → ℤ) :
    chart R d s →ₗ[R] chart R d s :=
  if h : Admissible s a then
    ((translate R a).toLinearMap.comp (chart R d s).subtype).codRestrict
      (chart R d s) (fun x => translate_mem x h)
  else 0

def actMap (R : Type) [CommRing R] (d : ℤ) (s : Finset σ) (a : σ → ℤ) :
    (twist R σ d).M s →ₗ[R] (twist R σ d).M s := twistMap R d s a

omit [LinearOrder σ] in
theorem twistMap_apply (ha : Admissible s a) (x : (twist R σ d).M s) (w : σ → ℤ) :
    (actMap R d s a x : chart R d s).val w = (x : chart R d s).val (w-a) := by
  unfold actMap
  rw [twistMap,dif_pos ha]
  exact translate_apply (x : chart R d s).val a w

def twistAction (R : Type) [CommRing R] (σ : Type) [Fintype σ] [LinearOrder σ] (d : ℤ) :
    Action (twist R σ d) where
  act := actMap R d
  one s x := by
    refine Subtype.ext (Finsupp.ext fun w => ?_)
    rw [twistMap_apply (admissible_zero _),sub_zero]
  add ha hb x := by
    refine Subtype.ext (Finsupp.ext fun w => ?_)
    rw [twistMap_apply (ha.add hb),twistMap_apply ha,twistMap_apply hb,sub_sub]
  nat ha h x := by
    refine Subtype.ext (Finsupp.ext fun w => ?_)
    rw [twistMap_apply (ha.mono h), twist_res, twist_res, twistMap_apply ha]

theorem twistAction_apply (ha : Admissible s a) (x : (twist R σ d).M s) (w : σ → ℤ) :
    ((twistAction R σ d).act s a x : chart R d s).val w = (x : chart R d s).val (w-a) :=
  twistMap_apply ha x w

end
end BinomialPowerSums.KatzTwist
