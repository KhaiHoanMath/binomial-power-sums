import BinomialPowerSums.SeedGaloisOrigin
import BinomialPowerSums.SeedDualConcomitant

/-!
# The complex span of the reduced factorial moments
-/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem smulK (c : ℂ) (v : L) : c • v = algebraMap ℂ K c • v := by
  rw [← HahnSeries.C_mul_eq_smul, ← LaurentSeries.algebraMap_apply, Algebra.smul_def]
  congr 1
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
  change _ = (((Polynomial.C c) : K) : L)
  rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C,LaurentSeries.algebraMap_apply]

theorem constantsTower : IsScalarTower ℂ K L := by
  constructor
  intro c a x
  rw [smulK, ← mul_smul, Algebra.smul_def c a]

attribute [local instance] constantsTower

theorem emb_C (c : ℂ) : emb (PowerSeries.C c) = algebraMap ℂ L c := by
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.ofPowerSeries_C c

theorem emb_X : emb PowerSeries.X = (HahnSeries.single 1) 1 := HahnSeries.ofPowerSeries_X

open Polynomial
theorem no_intertwiner [FiniteDimensional ℂ V]
    {B : Type*} [AddCommGroup B] [Module ℂ B] [Module K B] [IsScalarTower ℂ K B]
    (A : End ℂ V) (F : V →ₗ[ℂ] B) (h : ∀ x, F (A x) = (RatFunc.X : K)⁻¹ • F x)
    (x : V) : F x = 0 := by
  let y := (RatFunc.X : K)⁻¹
  have hp (p : ℂ[X]) : F ((aeval A p) x) = aeval y p • F x := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [aeval_C, aeval_C, Module.algebraMap_end_apply, map_smul, IsScalarTower.algebraMap_smul]
    | add p q ih iq =>
      rw [map_add, LinearMap.add_apply, map_add, ih, iq, map_add, add_smul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul, aeval_X, End.mul_apply, h, ih,
        map_mul (aeval y) X, aeval_X, mul_smul]
  obtain ⟨p, hm, hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℂ A
  have hx : Transcendental ℂ (RatFunc.X : K) := by
    convert! (@RatFunc.transcendental_X ℂ _ _) using 1

  have hn : aeval y p ≠ 0 := fun he ↦ hx
    (IsAlgebraic.inv_iff.mp ⟨p, hm.ne_zero, he⟩)
  have he := hp p
  rw [hz, LinearMap.zero_apply, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hn

/-- Scalar power series associated with a linear form on the array space. -/
def seriesOf (U : ℕ → V) (f : Dual ℂ V) : PowerSeries ℂ := PowerSeries.mk fun n ↦ f (U n)

def pairing (U : ℕ → V) : Dual ℂ V →ₗ[ℂ] L where
  toFun f := PrimeJet.emb (seriesOf U f)
  map_add' f g := by
    rw [← map_add]
    congr 1
  map_smul' c f := by
    rw [RingHom.id_apply, ← HahnSeries.C_mul_eq_smul, ← LaurentSeries.algebraMap_apply, ← emb_C, ← map_mul]
    congr 1
    ext n
    simp [seriesOf]

theorem ratX_mul (f : PowerSeries ℂ) :
    (RatFunc.X : K) • PrimeJet.emb f =
      PrimeJet.emb (PowerSeries.X * f) := by
  rw [Algebra.smul_def, map_mul, RatFunc.coe_X, emb_X]

theorem transfer_series (W U : ℕ → V) (T : End ℂ V) (h0 : W 0 = U 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n)) (f : Dual ℂ V) :
    pairing W f = pairing U f - (RatFunc.X : K) • pairing U (T.dualMap f) := by
  change PrimeJet.emb (seriesOf W f) =
    PrimeJet.emb (seriesOf U f) -
    (RatFunc.X : K) • PrimeJet.emb (seriesOf U (T.dualMap f))
  rw [ratX_mul, ← map_sub]
  congr 1
  ext n
  cases n with
  | zero => simp [seriesOf, h0, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n => simp [seriesOf, ht, PowerSeries.coeff_succ_X_mul]

theorem derivative_series (W U : ℕ → V) (A D : End ℂ V) (h0 : A (W 0) = 0)
    (hd : ∀ n : ℕ, ((n : ℂ)+1) • W (n+1) = A (W (n+1)) + D (U n)) (f : Dual ℂ V) :
    (RatFunc.X : K) • ComplexSeed.ambient.deriv (pairing W f) =
      pairing W (A.dualMap f) + (RatFunc.X : K) • pairing U (D.dualMap f) := by
  change (RatFunc.X : K) • CompanionJets.laurentD (PrimeJet.emb (seriesOf W f)) =
    PrimeJet.emb (seriesOf W (A.dualMap f)) +
    (RatFunc.X : K) • PrimeJet.emb (seriesOf U (D.dualMap f))
  rw [PrimeJet.deriv_emb, ratX_mul, ratX_mul, ← map_add]
  congr 1
  ext n
  cases n with
  | zero => simp [seriesOf, h0, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    have he := congrArg f (hd n)
    simpa [seriesOf, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
      using he

def coordinates (W : ℕ → V) : Submodule K L :=
  Submodule.span K (Set.range (pairing W))

theorem pairing_mem (W : ℕ → V) (f : Dual ℂ V) :
    pairing W f ∈ coordinates W := Submodule.subset_span ⟨f, rfl⟩

theorem transfer_mem [FiniteDimensional ℂ V]
    (W U : ℕ → V) (T : End ℂ V) (h0 : W 0 = U 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n)) (f : Dual ℂ V) :
    pairing U f ∈ coordinates W := by
  let M := coordinates W
  let F := (M.mkQ.restrictScalars ℂ).comp (pairing U)
  have hz (g : Dual ℂ V) : F (T.dualMap g) = (RatFunc.X : K)⁻¹ • F g := by
    have hq : M.mkQ (pairing W g) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (pairing_mem W g)
    rw [transfer_series W U T h0 ht g, map_sub, map_smul, sub_eq_zero] at hq
    change M.mkQ (pairing U (T.dualMap g)) = (RatFunc.X : K)⁻¹ • M.mkQ (pairing U g)
    rw [hq, inv_smul_smul₀ RatFunc.X_ne_zero]
  exact (Submodule.Quotient.mk_eq_zero M).mp (no_intertwiner T.dualMap F hz f)

theorem derivative_stable [FiniteDimensional ℂ V]
    (W U : ℕ → V) (T A D : End ℂ V) (h0 : W 0 = U 0) (ha : A (W 0) = 0)
    (ht : ∀ n, W (n+1) = U (n+1) - T (U n))
    (hd : ∀ n : ℕ, ((n : ℂ)+1) • W (n+1) = A (W (n+1)) + D (U n)) :
    ComplexSeed.ambient.Stable (coordinates W) := by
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
    rw [ComplexSeed.ambient.leibniz]
    exact (coordinates W).add_mem ((coordinates W).smul_mem _ hx) ((coordinates W).smul_mem _ hi)


theorem coordinates_bound [FiniteDimensional ℂ V]
    (W : ℕ → V) (S : Submodule ℂ V) (hw : ∀ n, W n ∈ S) :
    ∃ M : Submodule K L, Module.Finite K M ∧
      coordinates W ≤ M ∧ finrank K M ≤ finrank ℂ S := by
  classical
  let Y : ℕ → S := fun n ↦ ⟨_, hw n⟩
  let b := Module.finBasis ℂ (Dual ℂ S)
  let B := fun i ↦ pairing Y (b i)
  let M := Submodule.span K (Set.range B)
  refine ⟨M, Module.Finite.span_of_finite _ (Set.finite_range B), ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    let g : Dual ℂ S := f.comp S.subtype
    change pairing Y g ∈ M
    rw [← b.sum_repr g, map_sum]
    apply M.sum_mem
    intro i _
    rw [map_smul, ← IsScalarTower.algebraMap_smul K]
    exact M.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  · have hc := finrank_range_le_card (R := K) B
    rw [Fintype.card_fin] at hc
    exact hc.trans_eq Subspace.dual_finrank_eq


end
end BinomialPowerSums.SeedDual
