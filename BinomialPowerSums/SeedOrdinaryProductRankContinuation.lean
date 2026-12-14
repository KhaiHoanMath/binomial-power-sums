import BinomialPowerSums.SeedBesselCompanionContinuation
import BinomialPowerSums.SeedBesselTensorContinuation
import BinomialPowerSums.SeedSymmetricImageContinuation
import BinomialPowerSums.ShiftedLifting
import BinomialPowerSums.ChainDimensions

/-!
# The full ordinary Bessel-product rank without a Galois premise

The exact companion identities and the proved arithmetic independence
of companion germs show that the even primitive products are
independent. The tensor-chain argument then proves that actual Bessel
multiplication is injective on the whole symmetric square. Its
factorial-restored `r`th logarithmic derivative image therefore has
the sharp dimension `(r+1)^2 / 8` for every positive exponent.

This identifies the product-space dimension. Propagating a scalar seed
annihilator to this entire space remains a separate assertion.
-/

namespace BinomialPowerSums.SeedOrdinaryProductRankContinuation

open Polynomial Finset Companions TensorChains SeedFactorialContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation SeedBesselCompanionContinuation
  SeedBesselTensorContinuation SeedSymmetricImageContinuation
noncomputable section

private def restoredScalarGerm (r : ℕ) : LogSeries ℚ →ₗ[ℚ]
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ where
  toFun f := ((fun n => ((restore r f n).coeff 0 : ℂ)) :
    Filter.Germ (Filter.atTop : Filter ℕ) ℂ)
  map_add' f g := by
    rw [← Filter.Germ.coe_add]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun n => by
      simp only [restore, Pi.add_apply, map_add, coeff_add, Rat.cast_add]
  map_smul' c f := by
    rw [← Filter.Germ.coe_smul]
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun n => by
      simp only [restore, Pi.smul_apply, map_smul, coeff_smul, smul_eq_mul,
        Rat.cast_mul, Rat.smul_def, RingHom.id_apply]

private theorem restoredScalarGerm_primitive (r j : ℕ) :
    restoredScalarGerm r (primitive r (1 : ℚ) (2*j)) =
      ((fun n => (ordinaryCompanion r j n : ℂ)) :
        Filter.Germ (Filter.atTop : Filter ℕ) ℂ) := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun n => by
    change ((restore r (primitive r (1 : ℚ) (2*j)) n).coeff 0 : ℂ) =
      (ordinaryCompanion r j n : ℂ)
    rw [restore_ordinary_primitive, coeff_C_zero]

/-- All finite families of even primitive Bessel products are
independent. The proof uses the actual companion germ theorem. -/
theorem ordinary_primitives_linearIndependent (s q : ℕ) :
    LinearIndependent ℚ (fun j : Fin q => primitive (s+1) (1 : ℚ) (2*j.val)) := by
  apply LinearIndependent.of_comp (f := restoredScalarGerm (s+1))
  simpa only [Function.comp_def, restoredScalarGerm_primitive] using
    (ordinaryCompanion_linearIndependent s q).restrict_scalars' ℚ

/-- In particular the primitive arrays in the symmetric square have
independent images under the actual multiplication map. -/
theorem ordinary_bottom_images_linearIndependent (s : ℕ) :
    LinearIndependent ℚ (fun j : EvenIndex (s+1) =>
      productMap (s+1) (1 : ℚ) (bottom ℚ j.val)) := by
  let index (j : EvenIndex (s+1)) : Fin (s+1) :=
    ⟨j.val.val / 2, (Nat.div_le_self _ _).trans_lt j.val.isLt⟩
  have hi : Function.Injective index := by
    intro j k h
    have hv := congrArg Fin.val h
    have hj := Nat.even_iff.mp j.prop
    have hk := Nat.even_iff.mp k.prop
    apply Subtype.ext
    apply Fin.ext
    change j.val.val / 2 = k.val.val / 2 at hv
    omega
  have hh (j : EvenIndex (s+1)) : 2 * (index j).val = j.val.val := by
    have hj := Nat.even_iff.mp j.prop
    dsimp [index]
    omega
  have h := (ordinary_primitives_linearIndependent s (s+1)).comp index hi
  simpa only [Function.comp_def, hh, productMap_bottom] using h

/-- Actual Bessel multiplication is injective on the full ordinary
symmetric square, uniformly in the positive exponent. -/
theorem ordinary_product_injective (s : ℕ) :
    Function.Injective ((productMap (s+1) (1 : ℚ)).comp (symmetric ℚ (s+1)).subtype) :=
  symmetric_restriction_injective _ logLinear
    (productMap_logDerivative (s+1) (1 : ℚ))
    (ordinary_bottom_images_linearIndependent s)

/-- Factorial restoration as a linear map on all log series. -/
def restoreLinear (r : ℕ) : LogSeries ℚ →ₗ[ℚ] LogSeries ℚ where
  toFun := restore r
  map_add' f g := by funext n; exact (action _).map_add _ _
  map_smul' c f := by funext n; exact (action _).map_smul c _

/-- The actual restored logarithmic product space appearing in the
lower-order argument of the manuscript. -/
def restoredProductSpace (r : ℕ) : Submodule ℚ (LogSeries ℚ) :=
  Submodule.map ((restoreLinear r).comp (productMap r (1 : ℚ)))
    (Submodule.map (lower ℚ r ^ r) (symmetric ℚ r))

theorem mem_restoredProductSpace_iff (r : ℕ) (f : LogSeries ℚ) :
    f ∈ restoredProductSpace r ↔
      ∃ v ∈ symmetric ℚ r,
        restore r (logDerivative^[r] (productMap r (1 : ℚ) v)) = f := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [productMap_iterate]
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(lower ℚ r ^ r) v, ⟨v, hv, rfl⟩, ?_⟩
    rw [productMap_iterate]
    rfl

private theorem lower_power_symmetric (r p : ℕ) :
    Submodule.map (lower ℚ r ^ p) (symmetric ℚ r) ≤ symmetric ℚ r := by
  have hc (v : Space ℚ r) : swap ℚ r (lower ℚ r v) = lower ℚ r (swap ℚ r v) := by
    ext a b
    exact add_comm _ _
  have hp (v : Space ℚ r) :
      swap ℚ r ((lower ℚ r ^ p) v) = (lower ℚ r ^ p) (swap ℚ r v) := by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ', Module.End.mul_apply, hc, ih, Module.End.mul_apply]
  rintro _ ⟨v, hv, rfl⟩
  change swap ℚ r ((lower ℚ r ^ p) v) - (lower ℚ r ^ p) v = 0
  have hv' : swap ℚ r v = v := by
    exact sub_eq_zero.mp hv
  rw [hp, hv', sub_self]

/-- The sharp ordinary product-space dimension is unconditional in
every positive exponent. -/
theorem restoredProductSpace_finrank (s : ℕ) :
    Module.finrank ℚ (restoredProductSpace (s+1)) = (s+2)^2/8 := by
  let r := s+1
  let T := Submodule.map (lower ℚ r ^ r) (symmetric ℚ r)
  let F := ((restoreLinear r).comp (productMap r (1 : ℚ))).comp T.subtype
  have hi : Function.Injective F := by
    intro v w h
    have h₁ : productMap r (1 : ℚ) v.val = productMap r (1 : ℚ) w.val :=
      restore_injective r h
    have h₂ : (⟨v.val, lower_power_symmetric r r v.prop⟩ : symmetric ℚ r) =
        ⟨w.val, lower_power_symmetric r r w.prop⟩ :=
      ordinary_product_injective s h₁
    exact Subtype.ext (congrArg (fun x : symmetric ℚ r => x.val) h₂)
  have hrange : LinearMap.range F = restoredProductSpace r := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hi]
  exact (rank_symmetric ℚ r).trans (ChainDimensions.symmetric_sum r)

end
end BinomialPowerSums.SeedOrdinaryProductRankContinuation
