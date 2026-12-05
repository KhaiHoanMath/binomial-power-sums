import BinomialPowerSums.ProductLogResidue
import BinomialPowerSums.ProductLaurentCoefficients

/-! # The logarithmic complex on a split product chart and its punctured complement

For a split normal coordinate x, restriction from the logarithmic chart to
its punctured complement allows negative exponents in the coefficients of
both 1 and dlog x. Projection onto the nonnegative exponents is a chain
retraction. On each negative summand, division by its exponent contracts the
normal differential. The parameter connection fixes the spatial coordinate.
-/

namespace BinomialPowerSums.ProductLogResidue.Laurent

noncomputable section
open PeriodSubquotient

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Laurent coefficient modules consist of finite sums in the normal exponent. -/
abbrev LCoeff (V : Type*) [Zero V] := ℤ →₀ V

private def extend : Coeff V →ₗ[K] LCoeff V := Finsupp.lmapDomain V K Int.ofNat

@[simp] private theorem extend_nat (p : Coeff V) (n : ℕ) :
    extend (K := K) p (n : ℤ) = p n :=
  Finsupp.mapDomain_apply Int.ofNat_injective _ _

@[simp] private theorem extend_neg (p : Coeff V) {n : ℤ} (hn : n < 0) :
    extend (K := K) p n = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k,rfl⟩
  exact (Int.natCast_nonneg k).not_gt hn

private def truncate : LCoeff V →ₗ[K] Coeff V := Finsupp.lcomapDomain Int.ofNat Int.ofNat_injective

@[simp] private theorem truncate_nat (p : LCoeff V) (n : ℕ) :
    truncate (K := K) p n = p (n : ℤ) := rfl

private theorem extend_truncate (p : LCoeff V) (n : ℤ) :
    extend (K := K) (truncate (K := K) p) n = if n < 0 then 0 else p n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_lt_zero]

/-- Apply a scalar separately in each Laurent degree. -/
private def weight (c : ℤ → K) : LCoeff V →ₗ[K] LCoeff V where
  toFun p := Finsupp.onFinset p.support (fun n ↦ c n • p n) (by
    intro n hn
    contrapose! hn
    rw [Finsupp.notMem_support_iff.mp hn, smul_zero])
  map_add' p q := Finsupp.ext fun n ↦ smul_add (c n) (p n) (q n)
  map_smul' a p := Finsupp.ext fun n ↦ smul_comm (c n) a (p n)

variable (Ω : ℤ → Type*) [∀ q, AddCommGroup (Ω q)] [∀ q, Module K (Ω q)]
variable (d : ∀ q, Ω q →ₗ[K] Ω (q+1))

/-- Laurent forms in the basis 1, dlog x, with the normal factor on the left. -/
abbrev LForms (q : ℤ) := LCoeff (Ω (q+1)) × LCoeff (Ω q)

/-- The inclusion of the polynomial logarithmic forms into the punctured chart. -/
def includeLog (q : ℤ) : Forms Ω q →ₗ[K] LForms Ω q :=
  LinearMap.prodMap extend extend

open scoped TensorProduct LaurentPolynomial Polynomial in
/-- In both components the logarithmic inclusion is extension of coefficients
along the actual localization A[x] → A[x,x⁻¹]. -/
theorem includeLog_tensors {A : Type*} [CommRing A] [∀ i, Module A (Ω i)] (q : ℤ)
    (α : A[X] ⊗[A] Ω (q+1)) (β : A[X] ⊗[A] Ω q) :
    includeLog (K := K) Ω q (polynomialTensorCoeffs α, polynomialTensorCoeffs β) =
      (laurentTensorCoeffs ((Polynomial.toLaurentAlg.toLinearMap.rTensor (Ω (q+1))) α),
       laurentTensorCoeffs ((Polynomial.toLaurentAlg.toLinearMap.rTensor (Ω q)) β)) := by
  rw [laurentTensorCoeffs_restrict, laurentTensorCoeffs_restrict,
    Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
  rfl

/-- Drop the negative exponents from both components of a Laurent form. -/
def projectLog (q : ℤ) : LForms Ω q →ₗ[K] Forms Ω q :=
  LinearMap.prodMap truncate truncate

@[simp] theorem projectLog_includeLog (q : ℤ) (w : Forms Ω q) :
    projectLog (K := K) Ω q (includeLog (K := K) Ω q w) = w := by
  apply Prod.ext <;> ext n <;> exact extend_nat (K := K) _ _

/-- Exterior differentiation in the punctured normal coordinate. The Euler
factor in normal degree n is n because dx/x is fixed as the normal basis. -/
def openD (q : ℤ) : LForms Ω q →ₗ[K] LForms Ω (q+1) :=
  ((Finsupp.mapRange.linearMap (d (q+1))).comp (LinearMap.fst K _ _)).prod
    ((weight (fun n : ℤ ↦ (n : K))).comp (LinearMap.fst K _ _) -
      (Finsupp.mapRange.linearMap (d q)).comp (LinearMap.snd K _ _))

@[simp] theorem openD_fst (q : ℤ) (w : LForms Ω q) (n : ℤ) :
    (openD Ω d q w).1 n = d (q+1) (w.1 n) := rfl

@[simp] theorem openD_snd (q : ℤ) (w : LForms Ω q) (n : ℤ) :
    (openD Ω d q w).2 n = (n : K) • w.1 n - d q (w.2 n) := rfl

theorem openD_sq (dd : ∀ q a, d (q+1) (d q a) = 0) (q : ℤ) (w : LForms Ω q) :
    openD Ω d (q+1) (openD Ω d q w) = 0 := by
  apply Prod.ext <;> ext n <;> simp [dd]

/-- Restriction to the punctured chart is a chain map. -/
theorem includeLog_differential (q : ℤ) (w : Forms Ω q) :
    includeLog (K := K) Ω (q+1) (logD Ω d q w) = openD Ω d q (includeLog (K := K) Ω q w) := by
  apply Prod.ext
  · ext n
    change extend (K := K) (logD Ω d q w).1 n = d (q+1) (extend (K := K) w.1 n)
    cases n with
    | ofNat n => simp; rfl
    | negSucc n => simp
  · ext n
    change extend (K := K) (logD Ω d q w).2 n =
      (n : K) • extend (K := K) w.1 n - d q (extend (K := K) w.2 n)
    cases n with
    | ofNat n => simp [logD, Nat.cast_smul_eq_nsmul]
    | negSucc n => simp

/-- The original logarithmic differential as a linear map. -/
def logLinearD (q : ℤ) : Forms Ω q →ₗ[K] Forms Ω (q+1) where
  toFun := logD Ω d q
  map_add' u v := by
    apply (Function.LeftInverse.injective (projectLog_includeLog (K := K) Ω (q+1)))
    rw [map_add, includeLog_differential, includeLog_differential, includeLog_differential,
      map_add, map_add]
  map_smul' c u := by
    apply (Function.LeftInverse.injective (projectLog_includeLog (K := K) Ω (q+1)))
    rw [map_smul, includeLog_differential, includeLog_differential, map_smul, map_smul]
    rfl

/-- The nonnegative truncation is also a chain map. -/
theorem projectLog_differential (q : ℤ) (w : LForms Ω q) :
    projectLog (K := K) Ω (q+1) (openD Ω d q w) = logD Ω d q (projectLog (K := K) Ω q w) := by
  apply Prod.ext
  · ext n
    rfl
  · ext n
    change ((n : ℤ) : K) • w.1 (n : ℤ) - d q (w.2 (n : ℤ)) =
      n • w.1 (n : ℤ) - d q (w.2 (n : ℤ))
    simp [Nat.cast_smul_eq_nsmul]

private def invNegative (n : ℤ) : K := if n < 0 then (n : K)⁻¹ else 0

/-- Contraction with the Euler vector field divided by the normal exponent on
the principal part, and zero on the polynomial subcomplex. -/
def homotopy (q : ℤ) : LForms Ω (q+1) →ₗ[K] LForms Ω q :=
  ((weight (invNegative (K := K))).comp (LinearMap.snd K _ _)).prod 0

/-- The homotopy vanishes on the logarithmic subcomplex. -/
@[simp] theorem homotopy_includeLog (q : ℤ) (w : Forms Ω (q+1)) :
    homotopy (K := K) Ω q (includeLog (K := K) Ω (q+1) w) = 0 := by
  apply Prod.ext
  · ext n
    change invNegative (K := K) n • extend (K := K) w.2 n = 0
    by_cases hn : n < 0 <;> simp [invNegative, hn]
  · rfl

/-- Every homotopy value lies entirely in the principal part. -/
@[simp] theorem projectLog_homotopy (q : ℤ) (w : LForms Ω (q+1)) :
    projectLog (K := K) Ω q (homotopy (K := K) Ω q w) = 0 := by
  apply Prod.ext
  · ext n
    change invNegative (K := K) (n : ℤ) • w.2 (n : ℤ) = 0
    simp [invNegative]
  · ext n
    rfl

@[simp] theorem homotopy_sq (q : ℤ) (w : LForms Ω ((q+1)+1)) :
    homotopy (K := K) Ω q (homotopy (K := K) Ω (q+1) w) = 0 := by
  apply Prod.ext
  · ext n
    exact smul_zero (invNegative (K := K) n)
  · rfl

/-- The identity and inclusion after truncation are homotopic, with contraction
supported precisely on the negative exponents. -/
theorem homotopy_identity [CharZero K] (q : ℤ) (w : LForms Ω (q+1)) :
    openD Ω d q (homotopy (K := K) Ω q w) +
      homotopy (K := K) Ω (q+1) (openD Ω d (q+1) w) =
      w - includeLog (K := K) Ω (q+1) (projectLog (K := K) Ω (q+1) w) := by
  apply Prod.ext
  · ext n
    change d (q+1) (invNegative (K := K) n • w.2 n) +
      invNegative (K := K) n • ((n : K) • w.1 n - d (q+1) (w.2 n)) =
      w.1 n - extend (K := K) (truncate (K := K) w.1) n
    rw [extend_truncate]
    by_cases hn : n < 0
    · have hne : (n : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt hn)
      simp [invNegative, hn, smul_sub, smul_smul, hne]
    · simp [invNegative, hn]
  · ext n
    change (n : K) • (invNegative (K := K) n • w.2 n) - d q 0 + 0 =
      w.2 n - extend (K := K) (truncate (K := K) w.2) n
    rw [extend_truncate]
    by_cases hn : n < 0
    · have hne : (n : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt hn)
      simp [invNegative, hn, smul_smul, hne]
    · simp [invNegative, hn]

section Parameter

variable [Differential K] (D : ∀ q, Connection K (Ω q))

private def coeffConnection (q : ℤ) : Connection K (LCoeff (Ω q)) where
  deriv := Finsupp.mapRange.addMonoidHom (D q).deriv
  leibniz k p := Finsupp.ext fun n ↦ (D q).leibniz k (p n)

/-- The parameter differentiates coefficients and fixes the punctured normal coordinate. -/
def openConnection (q : ℤ) : Connection K (LForms Ω q) :=
  (coeffConnection Ω D (q+1)).prod (coeffConnection Ω D q)

theorem includeLog_horizontal (q : ℤ) :
    (parameterConnection Ω D q).Horizontal (openConnection Ω D q) (includeLog (K := K) Ω q) := by
  intro w
  apply Prod.ext
  · ext n
    change extend (K := K) ((parameterConnection Ω D q).deriv w).1 n =
      (D (q+1)).deriv (extend (K := K) w.1 n)
    cases n with
    | ofNat n => simp; rfl
    | negSucc n => simp
  · ext n
    change extend (K := K) ((parameterConnection Ω D q).deriv w).2 n =
      (D q).deriv (extend (K := K) w.2 n)
    cases n with
    | ofNat n => simp; rfl
    | negSucc n => simp

theorem projectLog_horizontal (q : ℤ) :
    (openConnection Ω D q).Horizontal (parameterConnection Ω D q) (projectLog (K := K) Ω q) := by
  intro w
  apply Prod.ext <;> ext n <;> rfl

theorem openD_horizontal (hd : ∀ q, (D q).Horizontal (D (q+1)) (d q)) (q : ℤ) :
    (openConnection Ω D q).Horizontal (openConnection Ω D (q+1)) (openD Ω d q) := by
  intro w
  apply Prod.ext
  · ext n
    exact hd (q+1) _
  · ext n
    change (n : K) • (D (q+1)).deriv (w.1 n) - d q ((D q).deriv (w.2 n)) =
      (D (q+1)).deriv ((n : K) • w.1 n - d q (w.2 n))
    rw [map_sub, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, hd]

theorem homotopy_horizontal (q : ℤ) :
    (openConnection Ω D (q+1)).Horizontal (openConnection Ω D q) (homotopy Ω q) := by
  intro w
  apply Prod.ext
  · ext n
    change invNegative (K := K) n • (D (q+1)).deriv (w.2 n) =
      (D (q+1)).deriv (invNegative (K := K) n • w.2 n)
    rw [(D (q+1)).leibniz]
    have h : Differential.deriv (invNegative (K := K) n) = 0 := by
      by_cases hn : n < 0
      · simp [invNegative, hn, Derivation.leibniz_inv]
      · simp [invNegative, hn]
    rw [h, zero_smul, zero_add]
  · ext n
    exact (D q).deriv.map_zero.symm

end Parameter
end
end BinomialPowerSums.ProductLogResidue.Laurent
