import BinomialPowerSums.SeedBlocksLattice

/-!
# A uniform degree bound for products of scaled derivatives

For each entry y of a finite family, all z^k y^(k) stay in a single
lattice. If the product of the k-th derivatives is a rational function,
its degree at infinity therefore tends to minus infinity, except where
it vanishes.
-/

namespace BinomialPowerSums.SeedGalois.Infinity

open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 5000

variable {E : Type} [Field E] [Algebra K E] [Differential E] [DifferentialAlgebra K E]
local notation "X₀" => (RatFunc.X : K)
local notation "ι" => algebraMap K E

omit [Differential E] [DifferentialAlgebra K E] in
theorem degree_bound {M : Submodule O E} (hm : M.FG) :
    ∃ b : ℤ, ∀ a : K, ι a ∈ M → a.intDegree ≤ b := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show (1 : E) ∉ (⊥ : Submodule K E) by simp)
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp hm
  obtain ⟨k,hk⟩ := (hs.image (fun y => (f y).intDegree)).bddAbove
  let m := max 0 k
  have h (x) (hx : x ∈ Submodule.span O s) : (f x).intDegree ≤ m := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact (hk ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    | zero => rw [map_zero,RatFunc.intDegree_zero]; exact le_max_left _ _
    | add x y _ _ ix iy => rw [map_add]; exact bounded_add (le_max_left _ _) ix iy
    | smul a x _ ih =>
      change (f (a.val • x)).intDegree ≤ m
      rw [map_smul,smul_eq_mul]
      exact bounded_mul (le_max_left _ _) a.prop ih
  refine ⟨max 0 (m-(f 1).intDegree),fun a ha => ?_⟩
  by_cases h0 : a = 0
  · rw [h0,RatFunc.intDegree_zero]; exact le_max_left _ _
  have hv := h _ ha
  have he : f (ι a) = a * f 1 := by rw [← smul_eq_mul,← map_smul,Algebra.smul_def,mul_one]
  rw [he,RatFunc.intDegree_mul h0 hf] at hv
  omega

theorem euler_scaled (x : E) (k : ℕ) :
    euler ((ι X₀)^k * x) = (ι X₀)^(k+1) * x′ + ι k * ((ι X₀)^k * x) := by
  have hz : (ι X₀)′ = 1 := by
    rw [deriv_algebraMap,← RatFunc.algebraMap_X,FifthComplex.parameter_polynomial,
      Polynomial.derivative_X,map_one,map_one]
  cases k with
  | zero => simp [euler]
  | succ k =>
    rw [euler,Derivation.leibniz,Derivation.leibniz_pow,hz,Nat.succ_sub_one]
    simp only [smul_eq_mul,nsmul_eq_mul,map_natCast,pow_succ]
    ring

theorem scaled_mem {M : Submodule O E} (hM : Stable M)
    {x : E} (hx : x ∈ M) (k : ℕ) :
    (ι X₀)^k * Differential.deriv^[k] x ∈ M := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h := hM _ ih
    rw [euler_scaled] at h
    have hk : (k : K) ∈ ring := by simp
    rw [Function.iterate_succ_apply']
    exact (M.add_mem_iff_left (mul_mem M hk ih)).mp h

omit [Differential E] [DifferentialAlgebra K E] in
private theorem product_mem (s : Finset E) (M : E → Submodule O E)
    (f : E → E) (hf : ∀ x ∈ s, f x ∈ M x) :
    (∏ x ∈ s, f x) ∈ ∏ x ∈ s, M x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (hf a (by simp)) (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

theorem polynomial_product (s : Finset E) (hs : s.Nonempty) (hg : ∀ x ∈ s, Good x) :
    ∃ k : ℕ, ∀ p : Polynomial ℂ,
      (∏ x ∈ s, Differential.deriv^[k] x) = ι (algebraMap (Polynomial ℂ) K p) → p = 0 := by
  classical
  have hex (x : E) : ∃ M : Submodule O E, M.FG ∧ Stable M ∧ (x ∈ s → x ∈ M) := by
    by_cases hx : x ∈ s
    · obtain ⟨N,hn,ht,hm⟩ := hg _ hx
      exact ⟨N,hn,ht,fun _ => hm⟩
    obtain ⟨N,hn,ht,_⟩ := good_base (E := E) 0
    exact ⟨N,hn,ht,fun he => (hx he).elim⟩
  choose M hf hM hx using hex
  have hfg (t : Finset E) : (∏ x ∈ t, M x).FG := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Submodule.one_eq_span]; exact Submodule.fg_span_singleton _
    | @insert a t ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih
  obtain ⟨b,hb⟩ := degree_bound (hfg s)
  let k := b.toNat + 1
  refine ⟨k,fun p he => ?_⟩
  have h := product_mem s M (fun x => (ι X₀)^k * Differential.deriv^[k] x)
    (fun x hm => scaled_mem (hM x) (hx x hm) k)
  rw [Finset.prod_mul_distrib,Finset.prod_const,he,← pow_mul,← map_pow,← map_mul,
    ← RatFunc.algebraMap_X,← map_pow,← map_mul] at h
  have hl := hb _ h
  by_contra hp
  rw [RatFunc.intDegree_polynomial,Polynomial.natDegree_mul
    (pow_ne_zero _ Polynomial.X_ne_zero) hp,Polynomial.natDegree_X_pow] at hl
  have hm := Nat.le_mul_of_pos_right k (Finset.card_pos.mpr hs)
  omega

end
end BinomialPowerSums.SeedGalois.Infinity
