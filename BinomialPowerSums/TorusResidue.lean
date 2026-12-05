import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Residue on the top logarithmic forms of the split torus

In the logarithmic volume basis, a top form is represented by a Laurent
polynomial. Its residue is the coefficient of the identity character.
Logarithmic partial derivatives have zero residue. Conversely, each
nonconstant character has a nonzero exponent in some coordinate, so it
can be integrated in that coordinate over a field of characteristic zero.
-/

namespace BinomialPowerSums.TorusResidue

open BinomialPowerSums.PeriodSubquotient
open scoped Differential

noncomputable section

variable {K : Type*} [Field K] {d : ℕ}

/-- Laurent polynomials on the split torus of dimension (d). -/
abbrev Laurent (K : Type*) [Field K] (d : ℕ) := AddMonoidAlgebra K (Fin d → ℤ)

/-- Multiply every Laurent coefficient by a weight depending on its exponent. -/
private def weight (w : (Fin d → ℤ) → K) (f : Laurent K d) : Laurent K d :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support (fun m => w m * f.coeff m)
    fun m h => Finsupp.mem_support_iff.mpr fun hz => h (by rw [hz, mul_zero]))

/-- The logarithmic partial derivative (T_i ∂/∂T_i). -/
def euler (i : Fin d) : Laurent K d →ₗ[K] Laurent K d where
  toFun := weight (fun m => (m i : K))
  map_add' f g := by
    ext m
    change (m i : K) * (f.coeff m + g.coeff m) = (m i : K) * f.coeff m + (m i : K) * g.coeff m
    rw [mul_add]
  map_smul' a f := by
    ext m
    change (m i : K) * (a * f.coeff m) = a * ((m i : K) * f.coeff m)
    rw [mul_left_comm]

@[simp] theorem coeff_euler (i : Fin d) (f : Laurent K d) (m : Fin d → ℤ) :
    (euler i f).coeff m = (m i : K) * f.coeff m := rfl

@[simp] theorem euler_single (i : Fin d) (m : Fin d → ℤ) (a : K) :
    euler i (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single m ((m i : K) * a) := by
  classical
  ext j
  by_cases h : m = j <;> simp [h]

/-- Product rule for each logarithmic coordinate derivation. -/
theorem euler_mul (i : Fin d) (f g : Laurent K d) :
    euler i (f * g) = euler i f * g + f * euler i g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f h hf hh => simp [add_mul, hf, hh, add_add_add_comm]
  | single m a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g h hg hh => simp [mul_add, hg, hh, add_add_add_comm]
    | single n b =>
      simp only [AddMonoidAlgebra.single_mul_single, euler_single, Pi.add_apply, Int.cast_add,
        ← AddMonoidAlgebra.single_add]
      congr 1
      ring

/-- Coefficient of the identity character in the logarithmic volume basis. -/
def residue : Laurent K d →ₗ[K] K where
  toFun f := f.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact forms in logarithmic top degree are the sums of partial derivatives
of coefficients of the logarithmic ((d-1))-forms. -/
def exactForms (K : Type*) [Field K] (d : ℕ) : Submodule K (Laurent K d) :=
  ⨆ i : Fin d, LinearMap.range (euler (K := K) i)

/-- The last differential of the logarithmic de Rham complex. In the usual
basis for the penultimate degree, the alternating sign is absorbed into
its indexed component. -/
def divergence : (Fin d → Laurent K d) →ₗ[K] Laurent K d :=
  ∑ i : Fin d, (euler i).comp (LinearMap.proj i)

theorem range_divergence : LinearMap.range (divergence (K := K) (d := d)) = exactForms K d := by
  apply le_antisymm
  · rintro z ⟨f, rfl⟩
    simp only [divergence, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j : Fin d => LinearMap.range (euler (K := K) j)) i) ⟨f i, rfl⟩
  · apply iSup_le
    rintro i z ⟨f, rfl⟩
    refine ⟨Pi.single i f, ?_⟩
    simp only [divergence, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero]
    · simp

theorem residue_surjective : Function.Surjective (residue (K := K) (d := d)) := by
  intro a
  exact ⟨AddMonoidAlgebra.single 0 a, Finsupp.single_eq_same⟩

/-- All nonconstant characters admit an explicit primitive in one coordinate. -/
theorem single_mem_exact [CharZero K] {m : Fin d → ℤ} (hm : m ≠ 0) (a : K) :
    AddMonoidAlgebra.single m a ∈ exactForms K d := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa [funext_iff] using hm
  apply (le_iSup (fun j : Fin d => LinearMap.range (euler (K := K) j)) i)
  refine ⟨AddMonoidAlgebra.single m (a / (m i : K)), ?_⟩
  rw [euler_single, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hi)]

/-- A logarithmic top form on a split torus is exact precisely when its
constant Laurent coefficient vanishes. -/
theorem exactForms_eq_ker_residue [CharZero K] :
    exactForms K d = LinearMap.ker residue := by
  apply le_antisymm
  · apply iSup_le
    intro i z hz
    obtain ⟨f, rfl⟩ := hz
    change ((0 : Fin d → ℤ) i : K) * f.coeff 0 = 0
    simp
  · intro f hf
    change f.coeff 0 = 0 at hf
    rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    apply Submodule.sum_mem
    intro m hm
    apply single_mem_exact
    intro h
    subst m
    exact (Finsupp.mem_support_iff.mp hm) hf

variable [Differential K]

/-- Differentiation in the base parameter leaves all characters fixed. -/
def coefficientConnection : Connection K (Laurent K d) where
  deriv := {
    toFun := AddMonoidAlgebra.map Differential.deriv.toLinearMap.toAddMonoidHom
    map_zero' := by ext; simp
    map_add' := by intro f g; ext; simp }
  leibniz := by
    intro a f
    ext m
    change Differential.deriv (a * f.coeff m) = a′ * f.coeff m + a * (f.coeff m)′
    rw [Derivation.leibniz]
    simp [mul_comm, add_comm]

/-- The rank-one coefficient connection. -/
def scalarConnection : Connection K K where
  deriv := Differential.deriv.toLinearMap.toAddMonoidHom
  leibniz := fun a b => by simp [Derivation.leibniz, mul_comm, add_comm]

theorem euler_horizontal (i : Fin d) :
    (coefficientConnection (K := K)).Horizontal coefficientConnection (euler i) := by
  intro f
  ext m
  change (m i : K) * (f.coeff m)′ = Differential.deriv ((m i : K) * f.coeff m)
  simp [Derivation.leibniz]

theorem residue_horizontal :
    (coefficientConnection (K := K) (d := d)).Horizontal scalarConnection residue :=
  fun _ => rfl

theorem exactForms_stable [CharZero K] :
    (coefficientConnection (K := K)).Stable (exactForms K d) := by
  rw [exactForms_eq_ker_residue]
  exact residue_horizontal.ker_stable

/-- Top logarithmic de Rham cohomology of the split torus in the Laurent
model, over a characteristic-zero field. Residue gives its explicit
identification with the coefficient field. -/
def topResidueEquiv [CharZero K] : (Laurent K d ⧸ exactForms K d) ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq (exactForms K d) (LinearMap.ker (residue (K := K) (d := d)))
    (exactForms_eq_ker_residue (K := K) (d := d))).trans
    ((residue (K := K) (d := d)).quotKerEquivOfSurjective (residue_surjective (K := K) (d := d)))

omit [Differential K] in
@[simp] theorem topResidueEquiv_mk [CharZero K] (f : Laurent K d) :
    topResidueEquiv ((exactForms K d).mkQ f) = f.coeff 0 := rfl

/-- The residue isomorphism intertwines the induced Gauss–Manin connection
on logarithmic top cohomology with the base field derivation. -/
theorem topResidueEquiv_horizontal [CharZero K] :
    (coefficientConnection.quotient (exactForms K d) exactForms_stable).Horizontal
      scalarConnection (topResidueEquiv (K := K) (d := d)).toLinearMap := by
  rintro ⟨f⟩
  rfl

end
end BinomialPowerSums.TorusResidue
