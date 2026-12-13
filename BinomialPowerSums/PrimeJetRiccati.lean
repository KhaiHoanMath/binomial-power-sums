import BinomialPowerSums.CompanionJetsCriterion
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Polynomial.Derivation

/-! # A residue obstruction to dependence on a Riccati solution

Suppose that `D y = a t y` and `D t = b - a t²`, with `t` transcendental.
If `y` were algebraic over the rational function field in `t`, then the
partial derivative with respect to `t` would extend to that field with
`y` adjoined. Its commutator with `D` makes the quotient of the partial
derivative of `y` by `y³` a primitive of `a/y²`.
-/

namespace BinomialPowerSums.PrimeJet

open CompanionJets RelativePeriodAlgebra IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin RatFunc
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private theorem partial_exists {t : L} (ht : Transcendental K t) :
    ∃ d : Derivation K K⟮t⟯ K⟮t⟯, d (AdjoinSimple.gen K t) = 1 := by
  let : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  let d := liftEtale (RatFunc K) (Polynomial.derivative' (R := K))
  let e := RatFunc.algEquivOfTranscendental t ht
  let D : Derivation K K⟮t⟯ K⟮t⟯ :=
    { toFun := fun x ↦ e (d (e.symm x))
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      map_one_eq_zero' := by simp
      leibniz' := by intro x y; simp [Derivation.leibniz, smul_eq_mul] }
  refine ⟨D, ?_⟩
  change e (d (e.symm (AdjoinSimple.gen K t))) = 1
  rw [RatFunc.algEquivOfTranscendental_symm_gen, ← RatFunc.algebraMap_X]
  unfold d
  rw [liftEtale_algebraMap]
  simp

private theorem primitive_of_commutator {F : Type} [Field F] (D P : Derivation ℤ F F)
    {a t y : F} (hy : y ≠ 0) (he : D y = a*t*y) (ha : P a = 0) (ht : P t = 1)
    (hc : ⁅D,P⁆ = (2*a*t) • P) :
    D (P y / y^3) = a / y^2 := by
  have hh := Derivation.congr_fun hc y
  rw [Derivation.commutator_apply, he, P.leibniz, P.leibniz, ha, ht] at hh
  simp only [Derivation.smul_apply, smul_eq_mul] at hh
  rw [D.leibniz_div, D.leibniz_pow, he, sub_eq_iff_eq_add.mp hh]
  simp only [smul_eq_mul, show 3-1 = (2:ℕ) by decide]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem riccati_primitive [CharZero K] (D : Derivation ℤ L L) (hk : StableBase K D)
    (a b : K) {t y : L} (hy : y ≠ 0) (ht : Transcendental K t)
    (he : D y = algebraMap K L a * t * y)
    (hr : D t = algebraMap K L b - algebraMap K L a * t^2)
    (halg : IsAlgebraic K⟮t⟯ y) : ∃ r : L, D r = algebraMap K L a / y^2 := by
  let E := K⟮t⟯
  let B := E⟮y⟯
  have hE : StableBase E D := by
    intro x
    refine ⟨⟨D x.val, ?_⟩, rfl⟩
    refine deriv_adjoin_mem D hk (le_refl E) ?_ x.property
    rintro _ (rfl : _ = t)
    rw [hr]
    exact E.sub_mem (E.algebraMap_mem b) (E.mul_mem (E.algebraMap_mem a)
      (pow_mem (mem_adjoin_simple_self _ _) _))
  have hB : ∀ x ∈ B, D x ∈ B := by
    intro x hx
    refine deriv_adjoin_mem D hE (le_refl B) ?_ hx
    rintro _ (rfl : _ = y)
    rw [he]
    have ha : algebraMap K L a ∈ B := B.algebraMap_mem (algebraMap K E a)
    have ht' : t ∈ B := B.algebraMap_mem (AdjoinSimple.gen K t)
    exact B.mul_mem (B.mul_mem ha ht') (mem_adjoin_simple_self _ _)
  have : Algebra.IsAlgebraic E B := isAlgebraic_adjoin_simple halg.isIntegral
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let : Algebra.FormallyEtale E B := Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨d,hd⟩ := partial_exists ht
  let P := (liftEtale B d).restrictScalars ℤ
  let Δ := restrictDerivation D B hB
  let ι := algebraMap E B
  let k (a : K) := ι (algebraMap K E a)
  let T := ι (AdjoinSimple.gen K t)
  let Y := AdjoinSimple.gen E y
  have hP (x : E) : P (ι x) = ι (d x) := liftEtale_algebraMap B d x
  have hk' (a : K) : P (k a) = 0 := by
    rw [show k a = ι (algebraMap K E a) from rfl, hP, d.map_algebraMap, map_zero]
  have hT : P T = 1 := (hP _).trans (by rw [hd, map_one])
  have hΔ : Δ T = k b - k a * T^2 := Subtype.ext hr
  have hΔ' : Δ Y = k a * T * Y := Subtype.ext he
  have hc : ⁅Δ,P⁆ = (2*k a*T) • P := by
    let S := ⁅Δ,P⁆ - (2*k a*T) • P
    have ht' : S T = 0 := by
      simp only [S, Derivation.sub_apply, Derivation.commutator_apply, hΔ, hT,
        Derivation.smul_apply, Derivation.map_one_eq_zero, map_sub, Derivation.leibniz,
        hk', Derivation.leibniz_pow, smul_eq_mul]
      norm_num
      ring
    have hk'' (c : K) : S (k c) = 0 := by
      obtain ⟨c', hc'⟩ := hk c
      have he' : Δ (k c) = k c' := Subtype.ext hc'
      simp only [S, Derivation.sub_apply, Derivation.commutator_apply, he', hk',
        Derivation.smul_apply, map_zero, smul_zero, sub_zero]
    apply sub_eq_zero.mp
    apply etale_derivation_ext (A := E)
    intro x
    change S (ι x) = 0
    obtain ⟨x,hx⟩ := x
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ht'
    | algebraMap c => exact hk'' c
    | add x y hx hy h₁ h₂ =>
      change S (ι (⟨x,hx⟩ + ⟨y,hy⟩)) = 0
      rw [map_add, map_add, h₁, h₂, add_zero]
    | mul x y hx hy h₁ h₂ =>
      change S (ι (⟨x,hx⟩ * ⟨y,hy⟩)) = 0
      rw [map_mul, S.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]
    | inv x hx h₁ =>
      change S (ι (⟨x,hx⟩ : E)⁻¹) = 0
      rw [map_inv₀, S.leibniz_inv, h₁, smul_zero]
  have hY : Y ≠ 0 := fun h ↦ hy (congrArg (fun z : B ↦ z.val) h)
  have hh := primitive_of_commutator Δ P hY hΔ' (hk' a) hT hc
  exact ⟨(P Y / Y^3 : B).val, congrArg (fun z : B ↦ z.val) hh⟩

end
end BinomialPowerSums.PrimeJet
