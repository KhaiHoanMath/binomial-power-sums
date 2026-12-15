import BinomialPowerSums.SeedGaloisFrame

/-!
# Functions regular at infinity

The local ring of the rational parameter at infinity is Noetherian,
and the logarithmic derivative of every rational function is regular
there after multiplication by the parameter.
-/

namespace BinomialPowerSums.SeedGalois.Infinity

open FifthComplex (K)
open scoped Differential RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

local notation "X₀" => (RatFunc.X : K)
local notation "ι" => algebraMap ℂ[X] K

theorem bounded_add {a b : K} {m : ℤ} (hm : 0 ≤ m)
    (ha : a.intDegree ≤ m) (hb : b.intDegree ≤ m) : (a+b).intDegree ≤ m := by
  by_cases h : b = 0
  · rwa [h,add_zero]
  by_cases h' : a+b = 0
  · rwa [h',RatFunc.intDegree_zero]
  exact (RatFunc.intDegree_add_le h h').trans (max_le ha hb)

theorem bounded_mul {a b : K} {m : ℤ} (hm : 0 ≤ m)
    (ha : a.intDegree ≤ 0) (hb : b.intDegree ≤ m) : (a*b).intDegree ≤ m := by
  by_cases h : a = 0
  · rwa [h,zero_mul,RatFunc.intDegree_zero]
  by_cases h' : b = 0
  · rwa [h',mul_zero,RatFunc.intDegree_zero]
  rw [RatFunc.intDegree_mul h h']
  omega

def ring : Subring K where
  carrier := {x | x.intDegree ≤ 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := bounded_add le_rfl
  mul_mem' := bounded_mul le_rfl
  neg_mem' := fun {x} hx => by change (-x).intDegree ≤ 0; rwa [RatFunc.intDegree_neg]

theorem divide {a b : K} (hb : b ≠ 0) (h : a.intDegree ≤ b.intDegree) :
    a / b ∈ ring := by
  by_cases ha : a = 0
  · rw [ha,zero_div]; exact ring.zero_mem
  change (a/b).intDegree ≤ 0
  rw [RatFunc.intDegree_div ha hb]
  omega

instance : IsNoetherianRing ring := by
  classical
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  by_cases h : ∀ x ∈ I, x = (0 : ring)
  · rw [show I = ⊥ from le_bot_iff.mp (fun x hx => h x hx)]
    exact Submodule.fg_bot
  push Not at h
  obtain ⟨x,hx,hne⟩ := h
  let P (n : ℕ) := ∃ y ∈ I, y ≠ (0 : ring) ∧ (-(y.val.intDegree)).toNat = n
  have hp : ∃ n, P n := ⟨_,x,hx,hne,rfl⟩
  obtain ⟨y,hy,hy',he⟩ := Nat.find_spec hp
  have hn : y.val ≠ 0 := fun hz => hy' (Subtype.ext hz)
  have heq : I = Submodule.span ring {y} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
    intro z hz
    by_cases hz' : z = 0
    · rw [hz']; exact Submodule.zero_mem _
    have hl := Nat.find_min' hp (show P ((-z.val.intDegree).toNat) from ⟨z,hz,hz',rfl⟩)
    have ha : z.val.intDegree ≤ 0 := z.prop
    have hb : y.val.intDegree ≤ 0 := y.prop
    refine Submodule.mem_span_singleton.mpr ⟨⟨_,divide hn (show z.val.intDegree ≤ y.val.intDegree
      by omega)⟩,Subtype.ext ?_⟩
    exact div_mul_cancel₀ _ hn
  rw [heq]
  exact Submodule.fg_span_singleton _

def delta (x : K) := X₀ * x′

private theorem logpoly (p : ℂ[X]) (hp : p ≠ 0) :
    delta (ι p) / ι p ∈ ring := by
  refine divide (RatFunc.algebraMap_ne_zero hp) ?_
  rw [delta,FifthComplex.parameter_polynomial,← RatFunc.algebraMap_X,← map_mul,
    RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
  by_cases h : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h,Polynomial.derivative_C,mul_zero]
    simp
  have he := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := p.derivative)
  rw [Polynomial.natDegree_X] at he
  have hl := Polynomial.natDegree_derivative_lt h
  omega

theorem logarithm (a : K) : delta a / a ∈ ring := by
  induction a using RatFunc.induction_on with
  | f p q hq =>
    by_cases hp : p = 0
    · rw [hp,map_zero,zero_div,div_zero]; exact ring.zero_mem
    have hp' : ι p ≠ 0 := RatFunc.algebraMap_ne_zero hp
    have hq' : ι q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have he : delta (ι p / ι q) / (ι p / ι q) = delta (ι p) / ι p - delta (ι q) / ι q := by
      rw [delta,Derivation.leibniz_div,smul_eq_mul,delta,delta]
      field_simp
      ring
    rw [he]
    exact ring.sub_mem (logpoly _ hp) (logpoly _ hq)

theorem delta_mem {a : K} (ha : a ∈ ring) : delta a ∈ ring := by
  by_cases h : a = 0
  · rw [h,delta,map_zero,mul_zero]; exact ring.zero_mem
  exact (div_mul_cancel₀ (delta a) h) ▸ ring.mul_mem (logarithm a) ha

end
end BinomialPowerSums.SeedGalois.Infinity
