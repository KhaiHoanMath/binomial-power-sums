import BinomialPowerSums.SeedBlocksInfinity

/-!
# Euler-stable lattices in a differential field

A function is bounded here if it belongs to a finite module over
the local ring at infinity preserved by the Euler derivative. The
rational functions have this property, as do sums and products.
-/

namespace BinomialPowerSums.SeedGalois.Infinity

open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {E : Type} [Field E] [Algebra K E] [Differential E] [DifferentialAlgebra K E]
abbrev O := ↥ring
local notation "X₀" => (RatFunc.X : K)
local notation "ι" => algebraMap K E

def euler (x : E) : E := ι X₀ * x′

def Stable (M : Submodule O E) : Prop := ∀ x ∈ M, euler x ∈ M

def Good (x : E) : Prop := ∃ M : Submodule O E, M.FG ∧ Stable M ∧ x ∈ M

omit [DifferentialAlgebra K E] in
theorem euler_add (x y : E) : euler (x+y) = euler x + euler y := by
  rw [euler,euler,euler,map_add,mul_add]

omit [DifferentialAlgebra K E] in
theorem euler_mul (x y : E) : euler (x*y) = euler x * y + x * euler y := by
  rw [euler,euler,euler,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem euler_base (a : K) : euler (ι a) = ι (delta a) := by
  rw [euler,deriv_algebraMap,delta,map_mul]

omit [Differential E] [DifferentialAlgebra K E] in
theorem mul_mem (M : Submodule O E) {a : K} (ha : a ∈ ring) {x : E} (hx : x ∈ M) :
    ι a * x ∈ M := by
  have h := M.smul_mem (⟨a,ha⟩ : O) hx
  change a • x ∈ M at h
  rwa [Algebra.smul_def] at h

omit [Differential E] [DifferentialAlgebra K E] in
theorem smul_eq (a : O) (x : E) : a • x = ι a.val * x := by
  exact Algebra.smul_def a.val x

theorem stable_span {s : Set E}
    (h : ∀ x ∈ s, euler x ∈ Submodule.span O s) : Stable (Submodule.span O s) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => rw [euler,map_zero,mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ ix iy => rw [euler_add]; exact Submodule.add_mem _ ix iy
  | smul a x hx ih =>
    rw [smul_eq,euler_mul,euler_base]
    exact Submodule.add_mem _ (mul_mem _ (delta_mem a.prop) hx) (mul_mem _ a.prop ih)

theorem good_base (a : K) : Good (ι a) := by
  refine ⟨O ∙ ι a,Submodule.fg_span_singleton _,stable_span ?_,
    Submodule.subset_span (Set.mem_singleton _)⟩
  rintro _ (rfl : _ = ι a)
  rw [euler_base]
  by_cases h : a = 0
  · rw [h,delta,map_zero,map_zero,mul_zero,map_zero]; exact Submodule.zero_mem _
  have he : ι (delta a / a) * ι a = ι (delta a) := by rw [← map_mul,div_mul_cancel₀ _ h]
  rw [← he]
  exact mul_mem _ (logarithm a) (Submodule.subset_span (Set.mem_singleton _))

omit [DifferentialAlgebra K E] in
theorem Stable.sup {M N : Submodule O E} (hm : Stable M) (hn : Stable N) : Stable (M ⊔ N) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hm _ ha,_,hn _ hb,(euler_add a b).symm⟩

omit [DifferentialAlgebra K E] in
theorem Stable.mul {M N : Submodule O E} (hm : Stable M) (hn : Stable N) : Stable (M * N) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [euler_mul]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul (hm _ ha) hb)
      (Submodule.mul_mem_mul ha (hn _ hb))
  · intro a b ha hb; rw [euler_add]; exact Submodule.add_mem _ ha hb

omit [DifferentialAlgebra K E] in
theorem Good.add {x y : E} (hx : Good x) (hy : Good y) : Good (x+y) := by
  obtain ⟨M,hm,hs,ha⟩ := hx
  obtain ⟨N,hn,ht,hb⟩ := hy
  exact ⟨M ⊔ N,hm.sup hn,hs.sup ht,Submodule.mem_sup.mpr ⟨x,ha,y,hb,rfl⟩⟩

omit [DifferentialAlgebra K E] in
theorem Good.mul {x y : E} (hx : Good x) (hy : Good y) : Good (x*y) := by
  obtain ⟨M,hm,hs,ha⟩ := hx
  obtain ⟨N,hn,ht,hb⟩ := hy
  exact ⟨M * N,hm.mul hn,hs.mul ht,Submodule.mul_mem_mul ha hb⟩

omit [DifferentialAlgebra K E] in
theorem Good.euler_mem {x : E} (hx : Good x) : Good (euler x) := by
  obtain ⟨M,hm,hs,ha⟩ := hx
  exact ⟨M,hm,hs,hs _ ha⟩

theorem Good.deriv {x : E} (hx : Good x) : Good (x′) := by
  have h := (good_base (E := E) X₀⁻¹).mul hx.euler_mem
  rwa [euler,map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero_iff ι (algebraMap K E).injective).mpr
    RatFunc.X_ne_zero)] at h

def regular (E : Type) [Field E] [Algebra K E] [Differential E] [DifferentialAlgebra K E] :
    Subalgebra K E where
  carrier := {x | Good x}
  add_mem' := fun hx hy => Good.add hx hy
  mul_mem' := fun hx hy => Good.mul hx hy
  zero_mem' := by simpa using (good_base (E := E) 0)
  one_mem' := by simpa using (good_base (E := E) 1)
  algebraMap_mem' := fun a => good_base a

omit [DifferentialAlgebra K E] in
theorem common {M : Submodule O E} (hm : M.FG) (h : ∀ x ∈ M, Good x) :
    ∃ N : Submodule O E, N.FG ∧ Stable N ∧ M ≤ N := by
  classical
  obtain ⟨s,rfl⟩ := hm
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,Submodule.span_empty]
    exact ⟨⊥,Submodule.fg_bot,fun x hx => by
      rw [Submodule.mem_bot] at hx; rw [hx,euler,map_zero,mul_zero]; exact Submodule.zero_mem _,
      le_rfl⟩
  | @insert x s hx ih =>
    rw [Finset.coe_insert,Submodule.span_insert] at h ⊢
    obtain ⟨M,hm,hs,hx⟩ := h x (Submodule.mem_sup_left (Submodule.subset_span
      (Set.mem_singleton _)))
    obtain ⟨N,hn,ht,hle⟩ := ih fun y hy => h y (Submodule.mem_sup_right hy)
    exact ⟨M ⊔ N,hm.sup hn,hs.sup ht,sup_le_sup (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) hle⟩

end
end BinomialPowerSums.SeedGalois.Infinity
