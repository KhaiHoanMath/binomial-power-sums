import BinomialPowerSums.FaceStratumDescent
import BinomialPowerSums.AugmentedCechTotal

/-! # Comparing relative forms with the Čech total of closed faces

Prepend the complex of forms vanishing on the facets to the ambient column
of the closed-face Čech complex. The first horizontal kernel is precisely
that relative submodule. The localized closed-face descent theorem supplies
exactness in higher horizontal degrees. Elimination along the finite
diagonals proves acyclicity of the entire augmented total.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham
noncomputable section
variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- The relative complex in column zero and the cubical face diagram in
the remaining columns. -/
def AugColumn : ℕ → ℕ → Type _
  | 0, q => AffineRelativeForms B q
  | p+1, q => Cochain B p q

instance augColumnGroup : (p q : ℕ) → AddCommGroup (AugColumn B p q)
  | 0, q => inferInstanceAs (AddCommGroup (AffineRelativeForms B q))
  | p+1, q => inferInstanceAs (AddCommGroup (Cochain B p q))

/-- The augmentation is inclusion of a relative form in the ambient column. -/
def augH : (p q : ℕ) → AugColumn B p q →+ AugColumn B (p+1) q
  | 0, q => (relativeToZero B q).toAddMonoidHom
  | p+1, q => (δ B p q).toAddMonoidHom

def augV : (p q : ℕ) → AugColumn B p q →+ AugColumn B p (q+1)
  | 0, q => (affineRelativeD B q).toAddMonoidHom
  | p+1, q => (vert B p q).toAddMonoidHom

/-- The relative differential changes sign in the comparison cone, and the
preexisting face column of index p keeps its original sign (−1)^p. -/
def signedAugV (p q : ℕ) : AugColumn B p q →+ AugColumn B p (q+1) := ((-1 : ℤ)^(p+1)) • augV B p q

private theorem augH_sq (p q : ℕ) (a : AugColumn B p q) : augH B (p+1) q (augH B p q a) = 0 := by
  cases p with
  | zero => exact (mem_relative_iff_δ_ambient_eq_zero B a.val).mp a.property
  | succ p => exact δ_squared B p q a

private theorem augV_sq (p q : ℕ) (a : AugColumn B p q) : augV B p (q+1) (augV B p q a) = 0 := by
  cases p with
  | zero => exact affineRelativeD_squared B a
  | succ p => exact vert_squared B p q a

private theorem augV_h (p q : ℕ) (a : AugColumn B p q) :
    augV B (p+1) q (augH B p q a) = augH B p (q+1) (augV B p q a) := by
  cases p with
  | zero => exact vert_relativeToZero B q a
  | succ p => exact (δ_vert B p q a).symm

theorem augH_zero_injective (q : ℕ) : Function.Injective (augH B 0 q) :=
  fun _ _ h => Subtype.ext ((ambient_bijective B q).1 h)

/-- The augmented total is exact when the positive-degree closed-face
Čech rows are exact. The degree-zero horizontal kernel is supplied by
the relative facet conditions and requires no hypothesis. -/
theorem augmented_exact_of_row_exact
    (he : ∀ p q, Function.Exact (δ B p q) (δ B (p+1) q)) (n q : ℕ)
    (x : CechTotal.Diagonal (AugColumn B) (n+1) q)
    (hx : CechTotal.d (AugColumn B) (augH B) (signedAugV B) (n+1) q x = 0) :
    ∃ b, CechTotal.d (AugColumn B) (augH B) (signedAugV B) n q b = x := by
  apply CechTotal.cocycle_is_boundary (AugColumn B) _ _ (augH_sq B) _ _ (augH_zero_injective B) _ n q x hx
  · intro p q a
    simp only [signedAugV,AddMonoidHom.zsmul_apply,map_zsmul,augV_sq,smul_zero]
  · intro p q a
    change (-1 : ℤ)^(p+1+1) • augV B (p+1) q (augH B p q a) +
      augH B p (q+1) (((-1 : ℤ)^(p+1)) • augV B p q a) = 0
    rw [map_zsmul,augV_h,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]
  · intro p q a ha
    cases p with
    | zero =>
      change a ∈ LinearMap.range (relativeToZero B q)
      rw [range_relativeToZero]
      exact ha
    | succ p => exact (he p q a).mp ha

/-- The augmented comparison of the relative de Rham complex with the
Čech complex of all closed-face strata is acyclic in every positive total
degree. The denominator and both coordinate dimensions are arbitrary. -/
theorem closedFace_augmented_total_exact (B : MvPolynomial (Index t c) K) (n q : ℕ)
    (x : CechTotal.Diagonal (AugColumn B) (n+1) q)
    (hx : CechTotal.d (AugColumn B) (augH B) (signedAugV B) (n+1) q x = 0) :
    ∃ b, CechTotal.d (AugColumn B) (augH B) (signedAugV B) n q b = x :=
  augmented_exact_of_row_exact B (exact_rows B) n q x hx

/-- The first map of the augmented total is injective, which gives vanishing
also in total degree zero. -/
theorem closedFace_augmented_zero_injective (B : MvPolynomial (Index t c) K) (q : ℕ) :
    Function.Injective (CechTotal.d (AugColumn B) (augH B) (signedAugV B) 0 q) :=
  fun _ _ h => augH_zero_injective B q (congrArg Prod.fst h)

section Parameter

variable [Differential K]

/-- Parameter differentiation on the additional column and the closed-face columns. -/
def augParameter : (p q : ℕ) → AugColumn B p q →+ AugColumn B p q
  | 0, q => (relativeDegreeConnection B q).deriv
  | p+1, q => (cochainConnection B p q).deriv

theorem augParameter_h (p q : ℕ) (a : AugColumn B p q) :
    augH B p q (augParameter B p q a) = augParameter B (p+1) q (augH B p q a) := by
  cases p with
  | zero => exact relativeToZero_horizontal B q a
  | succ p => exact δ_horizontal B p q a

theorem augParameter_v (p q : ℕ) (a : AugColumn B p q) :
    signedAugV B p q (augParameter B p q a) = augParameter B p (q+1) (signedAugV B p q a) := by
  have hv : augV B p q (augParameter B p q a) = augParameter B p (q+1) (augV B p q a) := by
    cases p with
    | zero => exact (affineRelativeD_horizontal B a).symm
    | succ p => exact vert_horizontal B p q a
  simp only [signedAugV,AddMonoidHom.zsmul_apply,map_zsmul,hv]

end Parameter

end

end BinomialPowerSums.FaceStratumCech
