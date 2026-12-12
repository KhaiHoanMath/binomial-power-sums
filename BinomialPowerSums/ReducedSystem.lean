import BinomialPowerSums.CanonicalLaurentPeriods
import BinomialPowerSums.MinimalDerivativeBasis
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A rational differential order bound from the compressed system

Use linear forms on the coefficient vectors. Modulo the span of the
coordinates of `W`, a linear form evaluated on `PU` intertwines the
transpose of `C` with multiplication by `1/x`. The transpose has an
annihilating polynomial over ℚ, whereas `1/x` is transcendental.
This supplies the inverse of the transfer system without choosing
coordinates or computing a determinant.
-/

namespace BinomialPowerSums.TensorChains
open DifferentialBound CentralBinomialGeometry RelativePeriodAlgebra
open Module Polynomial Finset
open scoped PowerSeries LaurentSeries HahnSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
noncomputable section

local notation "K" => RatFunc ℚ
local notation "L" => LaurentSeries ℚ

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

private theorem no_intertwiner [FiniteDimensional ℚ E]
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V]
    (A : End ℚ E) (F : E →ₗ[ℚ] V) (h : ∀ x, F (A x) = (RatFunc.X : K)⁻¹ • F x)
    (x : E) : F x = 0 := by
  let y := (RatFunc.X : K)⁻¹
  have hp (p : ℚ[X]) : F ((aeval A p) x) = aeval y p • F x := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [aeval_C, aeval_C, Module.algebraMap_end_apply, map_smul, IsScalarTower.algebraMap_smul]
    | add p q ih iq =>
      rw [map_add, LinearMap.add_apply, map_add, ih, iq, map_add, add_smul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, End.mul_apply, h, ih,
        map_mul (aeval y) X, aeval_X, mul_smul]
  obtain ⟨p, hm, hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℚ A
  have hx : Transcendental ℚ (RatFunc.X : K) := by
    convert! (@RatFunc.transcendental_X ℚ _ _) using 1
    exact Subsingleton.elim _ _
  have hn : aeval y p ≠ 0 := fun he ↦ hx
    (IsAlgebraic.inv_iff.mp ⟨p, hm.ne_zero, he⟩)
  have he := hp p
  rw [hz, LinearMap.zero_apply, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hn

/-- Scalar power series associated with a linear form on the array space. -/
def seriesOf (U : ℕ → E) (f : Dual ℚ E) : PowerSeries ℚ := PowerSeries.mk fun n ↦ f (U n)

private def pairing (U : ℕ → E) : Dual ℚ E →ₗ[ℚ] L where
  toFun f := HahnSeries.ofPowerSeries ℤ ℚ (seriesOf U f)
  map_add' f g := by
    rw [← map_add]
    congr 1
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_rat_smul]
    congr 1

private theorem ratX_mul (f : PowerSeries ℚ) :
    (RatFunc.X : K) • HahnSeries.ofPowerSeries ℤ ℚ f =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * f) := by
  rw [Algebra.smul_def, map_mul, RatFunc.coe_X, HahnSeries.ofPowerSeries_X]

private theorem transfer_series (W U : ℕ → E) (T : End ℚ E) (h0 : W 0 = U 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n)) (f : Dual ℚ E) :
    pairing W f = pairing U f - (RatFunc.X : K) • pairing U (T.dualMap f) := by
  change HahnSeries.ofPowerSeries ℤ ℚ (seriesOf W f) =
    HahnSeries.ofPowerSeries ℤ ℚ (seriesOf U f) -
    (RatFunc.X : K) • HahnSeries.ofPowerSeries ℤ ℚ (seriesOf U (T.dualMap f))
  rw [ratX_mul, ← map_sub]
  congr 1
  ext n
  cases n with
  | zero => simp [seriesOf, h0, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n => simp [seriesOf, ht, PowerSeries.coeff_succ_X_mul]

private theorem derivative_series (W U : ℕ → E) (A D : End ℚ E) (h0 : A (W 0) = 0)
    (hd : ∀ n : ℕ, ((n : ℚ)+1) • W (n+1) = A (W (n+1)) + D (U n)) (f : Dual ℚ E) :
    (RatFunc.X : K) • expansionConnection.deriv (pairing W f) =
      pairing W (A.dualMap f) + (RatFunc.X : K) • pairing U (D.dualMap f) := by
  change (RatFunc.X : K) • expansionDerivative (HahnSeries.ofPowerSeries ℤ ℚ (seriesOf W f)) =
    HahnSeries.ofPowerSeries ℤ ℚ (seriesOf W (A.dualMap f)) +
    (RatFunc.X : K) • HahnSeries.ofPowerSeries ℤ ℚ (seriesOf U (D.dualMap f))
  rw [expansionDerivative_ofPowerSeries, ratX_mul, ratX_mul, ← map_add]
  congr 1
  ext n
  cases n with
  | zero => simp [seriesOf, h0, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    have he := congrArg f (hd n)
    simpa [seriesOf, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
      using he

private def coordinates (W : ℕ → E) : Submodule K L :=
  Submodule.span K (Set.range (pairing W))

private theorem pairing_mem (W : ℕ → E) (f : Dual ℚ E) :
    pairing W f ∈ coordinates W := Submodule.subset_span ⟨f, rfl⟩

private theorem transfer_mem [FiniteDimensional ℚ E]
    (W U : ℕ → E) (T : End ℚ E) (h0 : W 0 = U 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n)) (f : Dual ℚ E) :
    pairing U f ∈ coordinates W := by
  let M := coordinates W
  let F := (M.mkQ.restrictScalars ℚ).comp (pairing U)
  have hz (g : Dual ℚ E) : F (T.dualMap g) = (RatFunc.X : K)⁻¹ • F g := by
    have hq : M.mkQ (pairing W g) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (pairing_mem W g)
    rw [transfer_series W U T h0 ht g, map_sub, map_smul, sub_eq_zero] at hq
    change M.mkQ (pairing U (T.dualMap g)) = (RatFunc.X : K)⁻¹ • M.mkQ (pairing U g)
    rw [hq, inv_smul_smul₀ RatFunc.X_ne_zero]
  exact (Submodule.Quotient.mk_eq_zero M).mp (no_intertwiner T.dualMap F hz f)

private theorem derivative_stable [FiniteDimensional ℚ E]
    (W U : ℕ → E) (T A D : End ℚ E) (h0 : W 0 = U 0) (ha : A (W 0) = 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n))
    (hd : ∀ n : ℕ, ((n : ℚ)+1) • W (n+1) = A (W (n+1)) + D (U n)) :
    expansionConnection.Stable (coordinates W) := by
  intro x hx
  unfold coordinates at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, rfl⟩ := h
    apply ((coordinates W).smul_mem_iff (show (RatFunc.X : K) ≠ 0 from RatFunc.X_ne_zero)).mp
    rw [derivative_series W U A D ha hd]
    exact (coordinates W).add_mem (pairing_mem _ _) ((coordinates W).smul_mem _
      (transfer_mem W U T h0 ht _))
  | zero => rw [map_zero]; exact (coordinates W).zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (coordinates W).add_mem hx hy
  | smul c x hx hi =>
    rw [expansionConnection.leibniz]
    exact (coordinates W).add_mem ((coordinates W).smul_mem _ hx) ((coordinates W).smul_mem _ hi)


private theorem coordinates_bound [FiniteDimensional ℚ E]
    (W : ℕ → E) (S : Submodule ℚ E) (hw : ∀ n, W n ∈ S) :
    ∃ M : Submodule K L, Module.Finite K M ∧
      coordinates W ≤ M ∧ finrank K M ≤ finrank ℚ S := by
  classical
  let Y : ℕ → S := fun n ↦ ⟨_, hw n⟩
  let b := Module.finBasis ℚ (Dual ℚ S)
  let B := fun i ↦ pairing Y (b i)
  let M := Submodule.span K (Set.range B)
  refine ⟨M, Module.Finite.span_of_finite _ (Set.finite_range B), ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    let g : Dual ℚ S := f.comp S.subtype
    change pairing Y g ∈ M
    rw [← b.sum_repr g, map_sum]
    apply M.sum_mem
    intro i _
    rw [map_smul, ← IsScalarTower.algebraMap_smul K]
    exact M.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  · have hc := finrank_range_le_card (R := K) B
    rw [Fintype.card_fin] at hc
    exact hc.trans_eq Subspace.dual_finrank_eq

/-- A closed system on an image space of dimension `d` supplies an equation
of order at most `d` for each coordinate of the initial vector. -/
theorem order_of_closed_system [FiniteDimensional ℚ E]
    (W U : ℕ → E) (T A D : End ℚ E) (S : Submodule ℚ E) (hw : ∀ n, W n ∈ S)
    (h0 : W 0 = U 0) (ha : A (W 0) = 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n))
    (hd : ∀ n : ℕ, ((n : ℚ)+1) • W (n+1) = A (W (n+1)) + D (U n)) (f : Dual ℚ E) :
    HasRationalOrderAtMost (finrank ℚ S) (seriesOf U f) := by
  obtain ⟨M, hM, hsub, hdim⟩ := coordinates_bound W S hw
  let d := finrank ℚ S
  have hj (n : ℕ) : laurentJet (seriesOf U f) n ∈ coordinates W := by
    induction n with
    | zero => exact transfer_mem W U T h0 ht f
    | succ n ih =>
      have he : expansionConnection.deriv (laurentJet (seriesOf U f) n) =
          laurentJet (seriesOf U f) (n+1) := by
        rw [laurentJet, laurentJet, Function.iterate_succ_apply']
        exact expansionDerivative_ofPowerSeries _
      rw [← he]
      exact derivative_stable W U T A D h0 ha ht hd _ ih
  let v : Fin (d+1) → L := fun i ↦ laurentJet (seriesOf U f) i.val
  have hle : Submodule.span K (Set.range v) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hsub (hj i.val)
  by_contra hn
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    exact hn ⟨c, ⟨i,hci⟩, hc⟩
  have hc := (Submodule.finrank_mono hle).trans hdim
  rw [finrank_span_eq_card hi, Fintype.card_fin] at hc
  exact Nat.not_succ_le_self d hc

end
end BinomialPowerSums.TensorChains
