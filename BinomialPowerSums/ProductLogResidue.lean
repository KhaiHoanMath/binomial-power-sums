import BinomialPowerSums.PeriodLinearCombinations
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Poincaré residue along a coordinate section

Write a polynomial logarithmic form on a product with the affine line as
`a(x) + dlog x ∧ b(x)`, with the normal differential on the left. Its residue
is the constant coefficient of `b`. Multiplying the normal component by `x`
embeds the regular forms, since `dx = x dlog x`. This constructs the short
exact sequence of complexes and its shifted differential for any coefficient
complex, which may already carry logarithmic poles in other coordinates.
-/

namespace BinomialPowerSums.ProductLogResidue

noncomputable section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]

/-- Polynomial coefficients with values in a module of forms. -/
abbrev Coeff (M : Type*) [Zero M] := ℕ →₀ M

/-- Multiplication by the normal coordinate. -/
def shift (p : Coeff M) : Coeff M := p.embDomain ⟨Nat.succ, Nat.succ_injective⟩

@[simp] theorem shift_zero (p : Coeff M) : shift p 0 = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  simp

@[simp] theorem shift_succ (p : Coeff M) (n : ℕ) : shift p (n+1) = p n :=
  Finsupp.embDomain_apply_self _ _ _

/-- Removing the constant term and dividing the remainder by the coordinate. -/
def tail (p : Coeff M) : Coeff M := p.comapDomain Nat.succ Nat.succ_injective.injOn

/-- The Euler derivative of a polynomial with module coefficients. -/
def euler (p : Coeff M) : Coeff M :=
  Finsupp.onFinset p.support (fun n ↦ n • p n) (by
    intro n h
    contrapose! h
    rw [Finsupp.notMem_support_iff.mp h, nsmul_zero])

@[simp] theorem euler_coeff (p : Coeff M) (n : ℕ) : euler p n = n • p n := rfl

/-- Differentiation in the normal coordinate in the regular basis. -/
def normal (p : Coeff M) : Coeff M := tail (euler p)

@[simp] theorem tail_coeff (p : Coeff M) (n : ℕ) : tail p n = p (n+1) := rfl

variable (Ω : ℤ → Type*) [∀ q, AddCommGroup (Ω q)] [∀ q, Module K (Ω q)]
variable (d : ∀ q, Ω q →ₗ[K] Ω (q+1))

/-- In degree `q+1` the two entries have tangential degrees `q+1` and `q`. -/
abbrev Forms (q : ℤ) := Coeff (Ω (q+1)) × Coeff (Ω q)

private abbrev coeffD (q : ℤ) : Coeff (Ω q) →ₗ[K] Coeff (Ω (q+1)) :=
  Finsupp.mapRange.linearMap (d q)

@[simp] private theorem coeffD_apply (q : ℤ) (a : Coeff (Ω q)) (n : ℕ) :
    coeffD Ω d q a n = d q (a n) := rfl

/-- Exterior derivative in the `dx` basis. -/
def regularD (q : ℤ) (w : Forms Ω q) : Forms Ω (q+1) :=
  (coeffD Ω d (q+1) w.1, normal w.1 - coeffD Ω d q w.2)

/-- Exterior derivative in the `dlog x` basis. -/
def logD (q : ℤ) (w : Forms Ω q) : Forms Ω (q+1) :=
  (coeffD Ω d (q+1) w.1, euler w.1 - coeffD Ω d q w.2)

/-- The inclusion of regular forms into logarithmic forms. -/
def inclusion (q : ℤ) : Forms Ω q →ₗ[K] Forms Ω q where
  toFun w := (w.1, shift w.2)
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · rfl
    · ext n
      cases n <;> simp
  map_smul' k u := by
    refine Prod.ext ?_ ?_
    · rfl
    · ext n
      cases n <;> simp

/-- Residue along the coordinate section. -/
def residue (q : ℤ) : Forms Ω q →ₗ[K] Ω q :=
  (Finsupp.lapply 0).comp (LinearMap.snd K _ _)

theorem inclusion_injective (q : ℤ) : Function.Injective (inclusion (K := K) Ω q) := by
  intro u v h
  refine Prod.ext ?_ ?_
  · simpa [inclusion] using congrArg (fun w : Forms Ω q ↦ w.1) h
  · ext n
    simpa [inclusion] using congrArg (fun w : Forms Ω q ↦ w.2 (n+1)) h

theorem residue_surjective (q : ℤ) : Function.Surjective (residue (K := K) Ω q) := by
  intro v
  refine ⟨(0, Finsupp.single 0 v), ?_⟩
  change Finsupp.single 0 v 0 = v
  simp

/-- The residue sequence is short exact in every degree. -/
theorem residue_exact (q : ℤ) :
    LinearMap.range (inclusion (K := K) Ω q) = LinearMap.ker (residue (K := K) Ω q) := by
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    exact shift_zero u.2
  · intro h
    change w.2 0 = 0 at h
    refine ⟨(w.1, tail w.2), Prod.ext rfl ?_⟩
    ext n
    cases n with
    | zero => exact (shift_zero _).trans h.symm
    | succ n => exact shift_succ _ n

/-- The inclusion commutes with the two exterior derivatives. -/
theorem inclusion_differential (q : ℤ) (w : Forms Ω q) :
    inclusion (K := K) Ω (q+1) (regularD Ω d q w) = logD Ω d q (inclusion (K := K) Ω q w) := by
  refine Prod.ext ?_ ?_
  · rfl
  · ext n
    change shift (normal w.1 - coeffD Ω d q w.2) n =
      (euler w.1 - coeffD Ω d q (shift w.2)) n
    cases n <;> simp [normal]

/-- On residues the exterior derivative becomes the negative of the
coefficient differential, as required by the shift of complexes. -/
theorem residue_differential (q : ℤ) (w : Forms Ω q) :
    residue (K := K) Ω (q+1) (logD Ω d q w) = -d q (residue (K := K) Ω q w) := by
  change (euler w.1 - coeffD Ω d q w.2) 0 = -d q (w.2 0)
  simp


/-- A residue class has the lift `dlog x ∧ b` with constant normal
coefficient. This splitting is available on the product chart. -/
def sectionForm (q : ℤ) (b : Ω q) : Forms Ω q := (0, Finsupp.single 0 b)

@[simp] theorem residue_sectionForm (q : ℤ) (b : Ω q) :
    residue (K := K) Ω q (sectionForm Ω q b) = b :=
  Finsupp.single_eq_same

theorem logD_sectionForm (q : ℤ) (b : Ω q) :
    logD Ω d q (sectionForm Ω q b) = sectionForm Ω (q+1) (-d q b) := by
  apply Prod.ext
  · exact (coeffD Ω d (q+1)).map_zero
  · ext n
    change n • (0 : Ω (q+1)) - d q (Finsupp.single 0 b n) = Finsupp.single 0 (-d q b) n
    by_cases hn : 0 = n <;> simp [hn]

section Homotopy
variable [CharZero K]

/-- Divide each positive normal degree by its exponent; the constant term
is sent to zero. -/
private def inverseEuler {V : Type*} [AddCommGroup V] [Module K V] (p : Coeff V) : Coeff V :=
  Finsupp.onFinset p.support (fun n ↦ ((n : K)⁻¹) • p n) (by
    intro n h
    contrapose! h
    rw [Finsupp.notMem_support_iff.mp h, smul_zero])

/-- Homotopy killing the positive powers of the normal coordinate. -/
def homotopy (q : ℤ) (w : Forms Ω (q+1)) : Forms Ω q := (inverseEuler (K := K) w.2, 0)

private def constantTerm {V : Type*} [AddCommGroup V] (p : Coeff V) : Coeff V :=
  Finsupp.single 0 (p 0)

/-- Projection onto the tangential constant forms and their logarithmic
partners. -/
def constantForms (q : ℤ) (w : Forms Ω q) : Forms Ω q :=
  (constantTerm w.1, constantTerm w.2)

/-- A chain homotopy retracts the product logarithmic complex onto its
constant tangential forms and a copy shifted by one. -/
theorem homotopy_identity (q : ℤ) (w : Forms Ω (q+1)) :
    logD Ω d q (homotopy (K := K) Ω q w) +
      homotopy (K := K) Ω (q+1) (logD Ω d (q+1) w) = w - constantForms Ω (q+1) w := by
  apply Prod.ext
  · ext n
    change d (q+1) (((n : K)⁻¹) • w.2 n) +
      (n : K)⁻¹ • (n • w.1 n - d (q+1) (w.2 n)) =
        w.1 n - Finsupp.single 0 (w.1 0) n
    cases n with
    | zero => simp
    | succ n =>
      have h : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [map_smul, smul_sub, ← Nat.cast_smul_eq_nsmul K (n+1) (w.1 _), smul_smul,
        inv_mul_cancel₀ h, one_smul, add_sub_cancel]
      simp
  · ext n
    change n • ((n : K)⁻¹ • w.2 n) - d q 0 + 0 = w.2 n - Finsupp.single 0 (w.2 0) n
    cases n with
    | zero => simp
    | succ n =>
      have h : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [← Nat.cast_smul_eq_nsmul K (n+1), smul_smul, mul_inv_cancel₀ h]
      simp

end Homotopy


section Parameter
open PeriodSubquotient
variable [Differential K] (D : ∀ q, Connection K (Ω q))

/-- The parameter acts on coefficients and fixes the spatial coordinate. -/
private def parameterOnCoeffs (q : ℤ) : Connection K (Coeff (Ω q)) where
  deriv := Finsupp.mapRange.addMonoidHom (D q).deriv
  leibniz k p := by
    ext n
    exact (D q).leibniz k (p n)

/-- Parameter connection on polynomial forms with or without the logarithmic
pole; both bases are fixed by the parameter. -/
def parameterConnection (q : ℤ) : Connection K (Forms Ω q) :=
  (parameterOnCoeffs Ω D (q+1)).prod (parameterOnCoeffs Ω D q)

theorem residue_horizontal (q : ℤ) :
    (parameterConnection Ω D q).Horizontal (D q) (residue Ω q) := fun _ ↦ rfl

theorem inclusion_horizontal (q : ℤ) :
    (parameterConnection Ω D q).Horizontal (parameterConnection Ω D q) (inclusion Ω q) := by
  intro w
  apply Prod.ext
  · rfl
  · ext n
    change shift ((parameterOnCoeffs Ω D q).deriv w.2) n = (D q).deriv (shift w.2 n)
    cases n with
    | zero => simp
    | succ n => simp; rfl

variable (hd : ∀ q, (D q).Horizontal (D (q+1)) (d q))
include hd

/-- If the coefficient differential is horizontal, so is the logarithmic
exterior derivative on the product chart. -/
theorem logD_horizontal (q : ℤ) (w : Forms Ω q) :
    logD Ω d q ((parameterConnection Ω D q).deriv w) =
      (parameterConnection Ω D (q+1)).deriv (logD Ω d q w) := by
  apply Prod.ext
  · ext n
    exact hd (q+1) (w.1 n)
  · ext n
    change n • (D (q+1)).deriv (w.1 n) - d q ((D q).deriv (w.2 n)) =
      (D (q+1)).deriv (n • w.1 n - d q (w.2 n))
    rw [map_sub, map_nsmul, hd q]

end Parameter

variable (dd : ∀ q a, d (q+1) (d q a) = 0)
include dd

theorem logD_sq (q : ℤ) (w : Forms Ω q) : logD Ω d (q+1) (logD Ω d q w) = 0 := by
  apply Prod.ext
  · ext n
    change d ((q+1)+1) (d (q+1) (w.1 n)) = 0
    exact dd _ _
  · ext n
    change n • d (q+1) (w.1 n) - d (q+1) (n • w.1 n - d q (w.2 n)) = 0
    simp [dd]

theorem regularD_sq (q : ℤ) (w : Forms Ω q) : regularD Ω d (q+1) (regularD Ω d q w) = 0 := by
  apply inclusion_injective (K := K) Ω ((q+1)+1)
  rw [map_zero, inclusion_differential, inclusion_differential, logD_sq Ω d dd]

end
end BinomialPowerSums.ProductLogResidue
