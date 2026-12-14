import BinomialPowerSums.FrobeniusChainSimplicity
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.OrderOfElement

/-!
# Monodromy bounds from bounded logarithmic expansions

After a finite power of monodromy, all coefficients in a finite collection
of algebraic functions are fixed. Translation of a logarithm lowers the
degree of a polynomial in that logarithm. These two facts give a sharp
nilpotence bound for a connection with a full basis of bounded logarithmic
solutions. The existence and logarithmic degree of geometric expansions
remain a geometric input, while the complete algebraic deduction is proved
here.
-/

namespace BinomialPowerSums.LogarithmicMonodromy

open Polynomial IntermediateField PeriodSubquotient
open scoped Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Polynomial

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The action of a turn on a polynomial in a translated logarithm is its
ordinary finite difference, once its coefficients are fixed. -/
theorem variation_eval (σ : Ω ≃ₐ[K] Ω) (y c : Ω)
    (hy : σ y = y+c) (p : Polynomial Ω) (hp : p.map σ.toRingHom = p) :
    variation σ (p.eval y) = (p.taylor c-p).eval y := by
  change σ.toRingHom (p.eval y) - p.eval y = _
  rw [← Polynomial.eval_map_apply σ.toRingHom,hp]
  change p.eval (σ y) - p.eval y = _
  rw [hy,
    Polynomial.eval_sub,Polynomial.taylor_eval]

/-- The `(q+1)`st variation kills every polynomial of degree at most `q`
in a translated logarithm, when the coefficients and translation are fixed. -/
theorem variation_eval_nilpotent (σ : Ω ≃ₐ[K] Ω) (y c : Ω)
    (hy : σ y = y+c) (hc : σ c = c) (q : ℕ) (p : Polynomial Ω)
    (hp : p.map σ.toRingHom = p) (hd : p.natDegree ≤ q) :
    (variation σ)^[q+1] (p.eval y) = 0 := by
  induction q generalizing p with
  | zero =>
    have he : p = C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hcoeff : σ (p.coeff 0) = p.coeff 0 := by
      change σ.toRingHom (p.coeff 0) = _
      simpa only [Polynomial.coeff_map] using
        congrArg (fun a : Polynomial Ω => a.coeff 0) hp
    rw [he,Polynomial.eval_C,Function.iterate_one,variation,hcoeff,sub_self]
  | succ q ih =>
    by_cases hp0 : p = 0
    · subst p
      simp only [Polynomial.eval_zero]
      exact Function.iterate_fixed (variation_zero σ) _
    let d : Polynomial Ω := p.taylor c-p
    have hdfix : d.map σ.toRingHom = d := by
      have hc' : σ.toRingHom c = c := hc
      simp only [d,Polynomial.map_sub,Polynomial.map_taylor,hp,hc']
    have hddeg : d.natDegree ≤ q := by
      by_cases hdz : d = 0
      · simp [hdz]
      have hlt : d.degree < p.degree :=
        Polynomial.degree_sub_lt_right (Polynomial.degree_taylor p c) hp0
          (Polynomial.leadingCoeff_taylor c p)
      rw [Polynomial.degree_eq_natDegree hdz,Polynomial.degree_eq_natDegree hp0] at hlt
      have hnat : d.natDegree < p.natDegree := WithBot.coe_lt_coe.mp hlt
      omega
    rw [Function.iterate_succ_apply,variation_eval σ y c hy p hp]
    exact ih d hdfix hddeg

/-- Positive powers of an additive logarithm translation add the matching
integer. -/
theorem pow_translation (σ : Ω ≃ₐ[K] Ω) (y : Ω) (hy : σ y = y+1) (m : ℕ) :
    (σ^m) y = y+(m : Ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_add,hy,map_natCast,Nat.cast_succ]
    abel

end Polynomial

section Algebraic

variable {A Ω : Type*} [Field A] [Field Ω] [Algebra A Ω]

/-- An algebraic element has finite orbit under any automorphism fixing
its coefficient field. -/
theorem algebraic_periodic (σ : Ω ≃ₐ[A] Ω) (x : Ω) (hx : IsAlgebraic A x) :
    ∃ m : ℕ, 0 < m ∧ (σ^m) x = x := by
  have : FiniteDimensional A A⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let τ : Equiv.Perm (A⟮x⟯ →ₐ[A] Ω) := {
    toFun := fun f => σ.toAlgHom.comp f
    invFun := fun f => σ.symm.toAlgHom.comp f
    left_inv := fun f => AlgHom.ext fun y => σ.symm_apply_apply (f y)
    right_inv := fun f => AlgHom.ext fun y => σ.apply_symm_apply (f y) }
  have he (m : ℕ) (f : A⟮x⟯ →ₐ[A] Ω) (y : A⟮x⟯) :
      (σ^m) (f y) = ((τ^m) f) y := by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ']
      exact congrArg σ ih
  refine ⟨orderOf τ,orderOf_pos τ,?_⟩
  have h := he (orderOf τ) (A⟮x⟯).val (AdjoinSimple.gen A x)
  rw [pow_orderOf_eq_one] at h
  exact h

/-- One finite power fixes a prescribed finite family of algebraic
coefficients simultaneously. -/
theorem finite_algebraic_period {ι : Type*} [Fintype ι]
    (σ : Ω ≃ₐ[A] Ω) (x : ι → Ω) (hx : ∀ i, IsAlgebraic A (x i)) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, (σ^m) (x i) = x i := by
  classical
  choose d hd hfix using fun i => algebraic_periodic σ (x i) (hx i)
  let m := ∏ i, d i
  refine ⟨m,Finset.prod_pos (fun i _ => hd i),?_⟩
  intro i
  have hdiv : d i ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c,hc⟩ := hdiv
  rw [hc,pow_mul,AlgEquiv.coe_pow]
  exact Function.iterate_fixed (hfix i) c

end Algebraic

section Connection

variable {K A C Ω V ι κ : Type*} [Field K] [Field A] [Field C] [Field Ω]
  [Algebra K A] [Algebra A Ω] [Algebra K Ω] [IsScalarTower K A Ω]
  [Algebra C Ω] [Differential K] [Differential Ω]
  [AddCommGroup V] [Module K V] [Fintype ι] [Fintype κ]

omit [Algebra K A] [IsScalarTower K A Ω] in
/-- Bounded logarithmic expansions of a full horizontal basis imply the
corresponding monodromy bound after one common finite ramification.

The coefficients may be arbitrary algebraic functions over the field fixed
by the turn; they need not lie in that fixed field itself. The coefficient
and connection base fields need not form a chosen scalar tower: their
automorphisms need only have the same action on the ambient field. -/
theorem bound_of_compatible_logarithmic_basis (D : Connection K V)
    (σ : Ω ≃ₐ[A] Ω) (turn : Ω ≃ₐ[K] Ω) (hturn : ∀ x, turn x = σ x)
    (y : Ω) (hy : σ y = y+1)
    (hc : ∀ a : Ω, a′ = 0 → ∃ c : C, a = algebraMap C Ω c)
    (hfix : ∀ c : C, σ (algebraMap C Ω c) = algebraMap C Ω c)
    (u : ι → V →ₗ[K] Ω) (hu : ∀ i, D.IsSolution (u i))
    (hi : LinearIndependent Ω u) (hspan : Submodule.span Ω (Set.range u) = ⊤)
    (b : Module.Basis κ K V) (q : ℕ) (p : ι → κ → Polynomial Ω)
    (he : ∀ i j, u i (b j) = (p i j).eval y)
    (hd : ∀ i j, (p i j).natDegree ≤ q)
    (ha : ∀ i j n, IsAlgebraic A ((p i j).coeff n)) :
    D.MonodromyBound turn (q+1) := by
  classical
  obtain ⟨m,hm,hcoeff⟩ := finite_algebraic_period σ
    (fun t : ι × κ × Fin (q+1) => (p t.1 t.2.1).coeff t.2.2.val)
    (fun t => ha _ _ _)
  let τ := turn^m
  have hτ (x : Ω) : τ x = (σ^m) x := by
    simp only [τ,AlgEquiv.coe_pow]
    exact congrArg (fun f : Ω → Ω => f^[m] x) (funext hturn)
  have hC (c : C) : τ (algebraMap C Ω c) = algebraMap C Ω c := by
    rw [hτ,AlgEquiv.coe_pow]
    exact Function.iterate_fixed (hfix c) m
  have hy' : τ y = y+(m : Ω) := (hτ y).trans (pow_translation σ y hy m)
  have hpfix (i : ι) (j : κ) : (p i j).map τ.toRingHom = p i j := by
    ext n
    rw [Polynomial.coeff_map]
    by_cases hn : n < q+1
    · exact (hτ _).trans (hcoeff (i,j,⟨n,hn⟩))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hd i j; omega),map_zero]
  let T := Connection.constantVariation τ hC (V := V)
  have hkill (i : ι) : (T^(q+1)) (u i) = 0 := by
    apply b.ext
    intro j
    rw [Connection.constantVariation_pow_apply,LinearMap.zero_apply,he]
    exact variation_eval_nilpotent τ y (m : Ω) hy' (by simp) q (p i j) (hpfix i j) (hd i j)
  refine ⟨m,hm,fun f hf x => ?_⟩
  have hs := Connection.solution_mem_constant_span D hc u hu hi hspan f hf
  have hle : Submodule.span C (Set.range u) ≤ (T^(q+1)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hkill i
  have hz := hle hs
  have hx := LinearMap.congr_fun hz x
  simpa only [T,Connection.constantVariation_pow_apply,LinearMap.zero_apply] using hx

/-- The scalar-tower form of the bounded logarithmic expansion criterion. -/
theorem bound_of_logarithmic_basis (D : Connection K V)
    (σ : Ω ≃ₐ[A] Ω) (y : Ω) (hy : σ y = y+1)
    (hc : ∀ a : Ω, a′ = 0 → ∃ c : C, a = algebraMap C Ω c)
    (hfix : ∀ c : C, σ (algebraMap C Ω c) = algebraMap C Ω c)
    (u : ι → V →ₗ[K] Ω) (hu : ∀ i, D.IsSolution (u i))
    (hi : LinearIndependent Ω u) (hspan : Submodule.span Ω (Set.range u) = ⊤)
    (b : Module.Basis κ K V) (q : ℕ) (p : ι → κ → Polynomial Ω)
    (he : ∀ i j, u i (b j) = (p i j).eval y)
    (hd : ∀ i j, (p i j).natDegree ≤ q)
    (ha : ∀ i j n, IsAlgebraic A ((p i j).coeff n)) :
    D.MonodromyBound (σ.restrictScalars K) (q+1) :=
  bound_of_compatible_logarithmic_basis D σ (σ.restrictScalars K) (fun _ => rfl)
    y hy hc hfix u hu hi hspan b q p he hd ha

end Connection

end
end BinomialPowerSums.LogarithmicMonodromy
