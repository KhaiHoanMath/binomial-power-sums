import BinomialPowerSums.DixonEllipticPeriod
import BinomialPowerSums.LaurentExpansionDerivative
import Mathlib.RingTheory.LaurentSeries

/-! # Diagonal extraction as a formal Laurent residue

For a power series in x and u, substitute u=t/x and expand first in t with
Laurent series in x as coefficients. The x-residue after multiplying by x⁻¹
recovers exactly the diagonal of the original power series.
-/
namespace BinomialPowerSums.DixonElliptic.FormalResidue

open PowerSeries
open scoped PowerSeries LaurentSeries HahnSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

/-- Interchange the two indices of a double power series. -/
def transpose : Surface →+* Surface where
  toFun f := mk fun i ↦ mk fun j ↦ coeff i (coeff j f)
  map_zero' := by ext i j; simp
  map_one' := by
    ext i j
    simp only [coeff_mk, coeff_one]
    split_ifs <;> simp_all
  map_add' f g := by ext i j; simp
  map_mul' f g := by
    ext i j
    simp only [coeff_mk, coeff_mul, map_sum]
    rw [Finset.sum_comm]

@[simp] theorem coeff_transpose (f : Surface) (i j : ℕ) :
    coeff j (coeff i (transpose f)) = coeff i (coeff j f) := by
  change coeff j (coeff i (mk (fun i ↦ mk (fun j ↦ coeff i (coeff j f))) : Surface)) = _
  simp

abbrev L := LaurentSeries ℚ
abbrev Double := LaurentSeries L

/-- The two parameters x (as a coefficient) and t (as a series variable). -/
def x₀ : L := HahnSeries.single 1 1
def x : Double := HahnSeries.C x₀
def t : Double := HahnSeries.single 1 1

/-- The map x↦x, u↦t/x with respect to the t-adic expansion. -/
def substitute : Surface →+* Double :=
  (HahnSeries.ofPowerSeries ℤ L).comp
    ((rescale x₀⁻¹).comp ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp transpose))

theorem transpose_X : transpose X = C (X : Inner) := by
  ext i j
  rw [coeff_transpose]
  simp only [coeff_X, coeff_C]
  split_ifs <;> simp_all [coeff_X]

theorem transpose_C_X : transpose (C (X : Inner)) = X := by
  ext i j
  rw [coeff_transpose]
  simp only [coeff_X, coeff_C]
  split_ifs <;> simp_all [coeff_X]

@[simp] theorem substitute_X : substitute X = x := by
  have resc (a b : L) : rescale a (C b) = C b := by
    ext i
    simp only [coeff_rescale, coeff_C]
    split_ifs <;> simp_all
  simp [substitute, transpose_X, x, x₀, resc]

@[simp] theorem substitute_C_X : substitute (C (X : Inner)) = t * HahnSeries.C x₀⁻¹ := by
  simp [substitute, transpose_C_X, t, mul_comm]

@[simp] theorem substitute_parameter : substitute (X * C (X : Inner)) = t := by
  have hn : x₀ ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  simp only [map_mul, substitute_X, substitute_C_X, x]
  rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, mul_one]

/-- Expand rational or Laurent parameter coefficients without introducing the fiber variable. -/
def scalarLaurent : L →+* Double where
  toFun f := f.map (HahnSeries.C : ℚ →+* L)
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one (HahnSeries.C : ℚ →+* L).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (HahnSeries.C : ℚ →+* L).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (HahnSeries.C : ℚ →+* L).toNonUnitalRingHom

@[simp] theorem scalarLaurent_coeff (z : L) (n : ℤ) : (scalarLaurent z).coeff n = HahnSeries.C (z.coeff n) := rfl

/-- The relative x-residue applied to the Laurent coefficients in t. -/
def residue (f : Double) : L := f.map (HahnSeries.coeff.addMonoidHom (-1 : ℤ))

@[simp] theorem residue_coeff (f : Double) (n : ℤ) : (residue f).coeff n = (f.coeff n).coeff (-1) := rfl

/-- Coefficientwise fiber residue commutes with an arbitrary Laurent scalar in t. -/
theorem residue_scalar (z : L) (f : Double) : residue (scalarLaurent z * f) = z * residue f := by
  ext n
  have h₁ : (scalarLaurent z).support ⊆ z.support := by
    intro i hi hz
    apply hi
    rw [scalarLaurent_coeff, hz, map_zero]
  have h₂ : (residue f).support ⊆ f.support := HahnSeries.support_map_subset f _
  rw [residue_coeff, HahnSeries.coeff_mul_left' z.isPWO_support h₁,
    HahnSeries.coeff_mul_right' f.isPWO_support h₂]
  change (HahnSeries.coeff.addMonoidHom (-1 : ℤ)) _ = _
  simp only [map_sum, scalarLaurent_coeff, HahnSeries.C_mul_eq_smul, residue_coeff,
    HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul]

private theorem x₀_pow_inv (n : ℕ) : x₀⁻¹ ^ n = HahnSeries.single (-(n : ℤ)) 1 := by
  have h : x₀⁻¹ = HahnSeries.single (-1) 1 := by
    apply inv_eq_of_mul_eq_one_right
    simp [x₀, HahnSeries.single_mul_single]
  rw [h, HahnSeries.single_pow]
  simp

/-- The residue on the iterated Laurent field computes the diagonal. -/
theorem residue_substitute (f : Surface) :
    residue (substitute f * HahnSeries.C x₀⁻¹) = HahnSeries.ofPowerSeries ℤ ℚ (diagonal f) := by
  ext n
  rw [residue_coeff, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
  change (((HahnSeries.ofPowerSeries ℤ L) _).coeff n * x₀⁻¹).coeff (-1) = _
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
    simp only [RingHom.coe_comp, Function.comp_apply, coeff_rescale, coeff_map]
    rw [mul_right_comm, ← pow_succ, x₀_pow_inv, mul_comm, HahnSeries.coeff_mul_single, mul_one]
    simp only [Int.natCast_succ]
    rw [show (-1 : ℤ) - -(n + 1) = n by omega, LaurentSeries.coeff_coe_powerSeries]
    simp [diagonal]
  | negSucc n =>
    change (((_ : L⟦X⟧) : Double).coeff (Int.negSucc n) * x₀⁻¹).coeff (-1) =
      ((diagonal f : Inner) : L).coeff (Int.negSucc n)
    simp [PowerSeries.coeff_coe]

attribute [local instance 2500] CentralBinomialGeometry.modRatExpansion

private def coeffDerivative : Double →+ Double where
  toFun f := f.map CentralBinomialGeometry.expansionDerivative.toLinearMap.toAddMonoidHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add _

private theorem coeffDerivative_leibniz (f g : Double) :
    coeffDerivative (f * g) = f * coeffDerivative g + g * coeffDerivative f := by
  apply HahnSeries.ext
  funext i
  have hf : (coeffDerivative f).support ⊆ f.support := HahnSeries.support_map_subset f _
  have hg : (coeffDerivative g).support ⊆ g.support := HahnSeries.support_map_subset g _
  rw [mul_comm g, HahnSeries.coeff_add, HahnSeries.coeff_mul_right' g.isPWO_support hg,
    HahnSeries.coeff_mul_left' f.isPWO_support hf]
  change CentralBinomialGeometry.expansionDerivative ((f*g).coeff i) = _
  rw [HahnSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change _ = f.coeff a.1 * CentralBinomialGeometry.expansionDerivative (g.coeff a.2) +
    CentralBinomialGeometry.expansionDerivative (f.coeff a.1) * g.coeff a.2
  rw [Derivation.leibniz]
  simp [smul_eq_mul, mul_comm]

/-- Fiber differentiation on the iterated Laurent field, keeping t fixed. -/
def fiberDerivative : Derivation ℤ Double Double :=
  Derivation.mk' coeffDerivative.toIntLinearMap coeffDerivative_leibniz

@[simp] theorem fiberDerivative_coeff (f : Double) (i : ℤ) :
    (fiberDerivative f).coeff i = CentralBinomialGeometry.expansionDerivative (f.coeff i) := rfl

theorem fiberDerivative_scalarLaurent (z : L) : fiberDerivative (scalarLaurent z) = 0 := by
  apply HahnSeries.ext
  funext i
  rw [fiberDerivative_coeff, scalarLaurent_coeff]
  apply HahnSeries.ext
  funext j
  rw [CentralBinomialGeometry.coeff_expansionDerivative]
  by_cases h : j + 1 = 0
  · have hj : j = -1 := by omega
    subst j
    norm_num
  · change ((j : ℚ) + 1) * (HahnSeries.single 0 (z.coeff i)).coeff (j+1) = 0
    rw [HahnSeries.coeff_single_of_ne h, mul_zero]

theorem fiberDerivative_x : fiberDerivative x = 1 := by
  have d : CentralBinomialGeometry.expansionDerivative x₀ = 1 := by
    apply HahnSeries.ext
    funext j
    rw [CentralBinomialGeometry.coeff_expansionDerivative]
    by_cases hj : j = 0
    · subst j
      simp [x₀]
    · have h : j + 1 ≠ 1 := by omega
      simp [x₀, hj, HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_one]
  apply HahnSeries.ext
  funext i
  rw [fiberDerivative_coeff]
  by_cases hi : i = 0
  · subst i
    simpa [x] using d
  · simp [x, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi, HahnSeries.coeff_one, hi]

theorem residue_fiberDerivative (f : Double) : residue (fiberDerivative f) = 0 := by
  ext n
  change (CentralBinomialGeometry.expansionDerivative (f.coeff n)).coeff (-1) = 0
  rw [CentralBinomialGeometry.coeff_expansionDerivative]
  norm_num

end
end BinomialPowerSums.DixonElliptic.FormalResidue
