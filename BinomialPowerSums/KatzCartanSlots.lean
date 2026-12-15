import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The prime iterate of a sum of slot derivatives

The operators replacing one input of a multilinear expression commute on
its *space of functions*.  This yields an integral error term divisible by
p even if the target has characteristic zero.  Inputs can be restricted to
a stable affine order and outputs to its lattice of differential forms.
-/

namespace BinomialPowerSums.KaehlerLie
open Function Finset
noncomputable section

variable {p : ℕ} {ι : Type*} [DecidableEq ι]

private theorem sum_pow_mod {R : Type*} [Ring R] (hp : p.Prime)
    (u : ι → R) (hc : ∀ i j, Commute (u i) (u j)) (s : Finset ι) :
    ∃ r : R, (∑ i ∈ s, u i)^p = (∑ i ∈ s, u i ^ p) + p*r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [hp.ne_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr⟩ := ih
    have he : Commute (u i) (∑ j ∈ s, u j) := Commute.sum_right _ _ _ fun j _ => hc i j
    obtain ⟨t,ht⟩ := he.exists_add_pow_prime_eq hp
    refine ⟨r + u i * (∑ j ∈ s, u j) * t, ?_⟩
    rw [sum_insert hi,sum_insert hi,ht,hr,mul_add]
    simp only [mul_assoc,add_assoc]

variable {A B M : Type*} [AddCommGroup B] [AddCommGroup M] (P : A → A)

private def slot (M : Type*) [AddCommGroup M] (i : ι) : Module.End ℤ ((ι → A) → M) where
  toFun w v := w (update v i (P (v i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slot_comm (M : Type*) [AddCommGroup M] (i j : ι) :
    Commute (slot P M i) (slot P M j) := by
  by_cases h : i = j
  · subst j
    exact Commute.refl _
  apply LinearMap.ext
  intro w
  funext v
  change w (update (update v i (P (v i))) j (P (update v i (P (v i)) j))) =
    w (update (update v j (P (v j))) i (P (update v j (P (v j)) i)))
  rw [update_of_ne (Ne.symm h),update_of_ne h,update_comm h]

private theorem slot_pow (i : ι) (k : ℕ) (w : (ι → A) → M) (v : ι → A) :
    (slot P M i ^ k) w v = w (update v i (P^[k] (v i))) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (slot P M i ^ k) w (update v i (P (v i))) = _
    rw [ih,update_self,update_idem,iterate_succ_apply]

variable [Fintype ι] (T : B →+ B) (e : M →+ B) (w : (ι → A) → M)
  (hw : ∀ v, T (e (w v)) = ∑ i, e (w (update v i (P (v i)))))

include hw in
private theorem slot_sum_pow (k : ℕ) (v : ι → A) :
    T^[k] (e (w v)) = e (((∑ i : ι, slot P M i)^k) w v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    have hsum (f : ι → B) : T^[k] (∑ i, f i) = ∑ i, T^[k] (f i) := by
      clear ih
      induction k with
      | zero => rfl
      | succ k hk => simp only [iterate_succ_apply',hk,map_sum]
    rw [iterate_succ_apply,hw,hsum,pow_succ',Module.End.mul_apply,LinearMap.sum_apply,
      Finset.sum_apply,map_sum]
    exact sum_congr rfl fun i _ => ih _

include hw in
/-- Integral prime-iterate formula. The witness lives in the original output
group M, before applying the additive map into the ambient group B. -/
theorem prime_slots_mod (hp : p.Prime) (v : ι → A) :
    ∃ r : M, T^[p] (e (w v)) =
      (∑ i, e (w (update v i (P^[p] (v i))))) + p • e r := by
  obtain ⟨r,hr⟩ := sum_pow_mod hp (slot P M) (slot_comm P M) (univ : Finset ι)
  refine ⟨r w v, ?_⟩
  rw [slot_sum_pow P T e w hw,hr,LinearMap.add_apply,Module.End.mul_apply,
    Module.End.natCast_apply,LinearMap.sum_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
    map_add,map_nsmul,map_sum]
  simp only [slot_pow]

/-- Prime-iterate formula in characteristic p. -/
theorem prime_slots (w : (ι → A) → B) (hw : ∀ v, T (w v) = ∑ i, w (update v i (P (v i))))
    (hp : p.Prime) (hchar : ∀ z : B, p • z = 0) (v : ι → A) :
    T^[p] (w v) = ∑ i, w (update v i (P^[p] (v i))) := by
  obtain ⟨r,hr⟩ := prime_slots_mod P T (AddMonoidHom.id B) w hw hp v
  simpa only [AddMonoidHom.id_apply,hchar,add_zero] using hr

end
end BinomialPowerSums.KaehlerLie
