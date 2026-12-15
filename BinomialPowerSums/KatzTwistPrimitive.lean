import BinomialPowerSums.KatzTwistWeights
import BinomialPowerSums.KatzTwistCone
import Mathlib.Data.Set.Finite.Lattice

/-!
# Integral Laurent contraction of the projective Čech complex

The differential preserves the exponent vector. On each weight admitting
a nonnegative entry the standard cone at that entry contracts positive
cohomology. For degree zero a negative entry elsewhere is also needed,
since the zero label is excluded from the unaugmented Čech complex.
The union of the supports on the finitely many faces is finite, so
these coefficientwise primitives assemble into actual Laurent sections.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type} [LinearOrder σ] [Fintype σ] {R : Type} [CommRing R] {d : ℤ} {q : ℕ}

def coeff (x : (twist R σ d).C q) (w : σ → ℤ) (s : Face σ q) : R :=
  (x s : chart R d s.val).val w

omit [LinearOrder σ] in
theorem coeff_vanish (x : (twist R σ d).C q) (w : σ → ℤ) (s : Face σ q)
    (h : ¬ Allowed d s.val w) : coeff x w s = 0 :=
  (x s : chart R d s.val).prop w h

theorem coeff_d (x : (twist R σ d).C q) (w : σ → ℤ) (s : Face σ (q+1)) :
    coeff ((twist R σ d).d q x) w s = delta (coeff x w) s := by
  let f : (twist R σ d).M s.val →ₗ[R] R := (Finsupp.lapply w).comp (chart R d s.val).subtype
  change f ((twist R σ d).d q x s) = _
  rw [KatzCoherent.Presheaf.d_apply,map_sum,delta_attach]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

def CanContract (q : ℕ) (w : σ → ℤ) : Prop :=
  (0 < q ∨ ∃ i, w i < 0) ∧ ∃ j, 0 ≤ w j

theorem Allowed.delete_vertex {s : Face σ q} {w : σ → ℤ} {j : σ} (hw : CanContract q w)
    (hj : 0 ≤ w j) (ha : Allowed d (insert j s.val) w) : Allowed d s.val w := by
  have he (i : σ) (hi : w i < 0) : i ∈ s.val := by
    rcases mem_insert.mp (ha.2.2 i hi) with h | h
    · exact False.elim ((not_lt.mpr hj) (h ▸ hi))
    · exact h
  refine ⟨?_,ha.2.1,he⟩
  rcases hw.1 with h | ⟨i,hi⟩
  · exact card_pos.mp (s.prop.symm ▸ h)
  · exact ⟨i,he i hi⟩

open Classical in
def primitiveCoeff (x : (twist R σ d).C (q+1)) (s : Face σ q) (w : σ → ℤ) : R :=
  if h : CanContract q w then cone h.2.choose (coeff x w) s else 0

theorem primitiveCoeff_finite (x : (twist R σ d).C (q+1)) (s : Face σ q) :
    (Function.support (primitiveCoeff x s)).Finite := by
  classical
  let f (u : Face σ (q+1)) := ((x u : chart R d u.val).val.support : Set (σ → ℤ))
  have hf : (⋃ u, f u).Finite := Set.finite_iUnion fun u => Finset.finite_toSet _
  apply hf.subset
  intro w hw
  change primitiveCoeff x s w ≠ 0 at hw
  rw [primitiveCoeff] at hw
  split at hw
  next h =>
    rw [cone] at hw
    split at hw
    next => exact False.elim (hw rfl)
    next hj =>
      refine Set.mem_iUnion.mpr ⟨grow s h.2.choose hj,Finsupp.mem_support_iff.mpr ?_⟩
      intro he
      exact hw (by rw [coeff,he,smul_zero])
  next => exact False.elim (hw rfl)

theorem primitiveCoeff_mem (x : (twist R σ d).C (q+1)) (s : Face σ q) (w : σ → ℤ)
    (hw : ¬ Allowed d s.val w) : primitiveCoeff x s w = 0 := by
  rw [primitiveCoeff]
  split
  next h =>
    rw [cone]
    split
    next => rfl
    next hj =>
      rw [coeff_vanish x w (grow s h.2.choose hj)
        (fun ha => hw (Allowed.delete_vertex h h.2.choose_spec ha)),smul_zero]
  next => rfl

def primitive (x : (twist R σ d).C (q+1)) : (twist R σ d).C q :=
  fun s => ⟨Finsupp.ofSupportFinite (primitiveCoeff x s) (primitiveCoeff_finite x s),
    primitiveCoeff_mem x s⟩

theorem coeff_primitive (x : (twist R σ d).C (q+1)) (w : σ → ℤ) (s : Face σ q) :
    coeff (primitive x) w s = primitiveCoeff x s w := rfl

def remainder (x : (twist R σ d).C (q+1)) : (twist R σ d).C (q+1) :=
  x - (twist R σ d).d q (primitive x)

theorem remainder_eq_zero (x : (twist R σ d).C (q+1))
    (hx : (twist R σ d).d (q+1) x = 0) (w : σ → ℤ)
    (hw : CanContract q w) (s : Face σ (q+1)) : coeff (remainder x) w s = 0 := by
  have hc : ∀ t, delta (coeff x w) t = 0 := by
    intro t
    rw [← coeff_d,hx]
    rfl
  have hp : coeff (primitive x) w = cone hw.2.choose (coeff x w) := by
    funext t
    rw [coeff_primitive,primitiveCoeff,dif_pos hw]
  change coeff x w s - coeff ((twist R σ d).d q (primitive x)) w s = 0
  rw [coeff_d,hp,delta_cone _ _ hc,sub_self]

theorem remainder_bounded (x : (twist R σ d).C (q+1))
    (hx : (twist R σ d).d (q+1) x = 0) (w : σ → ℤ)
    (s : Face σ (q+1)) (hw : ¬ Bounded d w) : coeff (remainder x) w s = 0 := by
  by_cases hm : Mixed w
  · exact remainder_eq_zero x hx w ⟨Or.inr hm.1,hm.2⟩ s
  · exact coeff_vanish _ w s (fun ha => hw (ha.bounded_of_not_mixed hm))

end
end BinomialPowerSums.KatzTwist
