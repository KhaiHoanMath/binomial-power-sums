import BinomialPowerSums.NilpotentExponentialBounds
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A nilpotent residue bounds formal logarithmic monodromy

For a fixed gauge `H` and a fixed nilpotent residue `N`, translating the
formal logarithm by a scalar changes `H exp(t N)` by the expected right
multiplier. The exact residue nilpotence bound therefore bounds every
entry's iterated variation. No geometric residue theorem is assumed or
asserted here.
-/

namespace BinomialPowerSums.FormalMonodromy

open scoped Matrix
noncomputable section

section Ring

variable {A : Type*} [Ring A]

def variation (φ : A →+* A) (a : A) : A := φ a - a

theorem variation_mul_fixed (φ : A →+* A) (a b : A) (hb : φ b = b) :
    variation φ (a*b) = variation φ a*b := by
  simp only [variation,map_mul,hb,sub_mul]

/-- A fixed right multiplier computes every iterated variation. -/
theorem variation_iterate (φ : A →+* A) (a b : A)
    (ha : variation φ a = a*b) (hb : φ b = b) (q : ℕ) :
    (variation φ)^[q] a = a*b^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply',ih,
      variation_mul_fixed φ a (b^q) (by rw [map_pow,hb]),ha,
      mul_assoc,← pow_succ']

end Ring

section Matrices

variable {S n : Type*} [Field S] [CharZero S] [Fintype n] [DecidableEq n]

omit [CharZero S] in
theorem variation_iterate_entry (σ : S →+* S) (M : Matrix n n S)
    (q : ℕ) (i j : n) :
    ((variation σ.mapMatrix)^[q] M) i j = (variation σ)^[q] (M i j) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change σ (((variation σ.mapMatrix)^[q] M) i j) -
      ((variation σ.mapMatrix)^[q] M) i j = _
    rw [ih]
    rfl

def vectorVariation (σ : S →+* S) (v : n → S) : n → S := fun i => σ (v i)-v i

omit [CharZero S] in
theorem vectorVariation_mulVec_fixed (σ : S →+* S) (M : Matrix n n S)
    (v : n → S) (hv : ∀ i, σ (v i) = v i) :
    vectorVariation σ (M *ᵥ v) = variation σ.mapMatrix M *ᵥ v := by
  have hv' : σ ∘ v = v := funext hv
  ext i
  simp only [vectorVariation,variation,Matrix.sub_mulVec,Pi.sub_apply]
  rw [RingHom.map_mulVec,hv']
  rfl

omit [CharZero S] in
theorem vectorVariation_iterate_mulVec_fixed (σ : S →+* S) (M : Matrix n n S)
    (v : n → S) (hv : ∀ i, σ (v i) = v i) (q : ℕ) :
    (vectorVariation σ)^[q] (M *ᵥ v) =
      ((variation σ.mapMatrix)^[q] M) *ᵥ v := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      vectorVariation_mulVec_fixed σ _ v hv]

theorem map_nilpotent_exponential (σ : S →+* S) (N : Matrix n n S)
    (hn : IsNilpotent N) (hN : N.map σ = N) (t : S) :
    (IsNilpotent.exp (t • N)).map σ = IsNilpotent.exp (σ t • N) := by
  have ht : (t • N).map σ = σ t • N := by
    ext i j
    have h : σ (N i j) = N i j := congrFun (congrFun hN i) j
    change σ (t*N i j) = σ t*N i j
    rw [map_mul,h]
  exact (IsNilpotent.map_exp (hn.smul t) σ.mapMatrix).trans (congrArg IsNilpotent.exp ht)

/-- Translation by any scalar has the finite exponential as multiplier. -/
theorem gauge_exponential_translation (σ : S →+* S)
    (H N : Matrix n n S) (hn : IsNilpotent N)
    (hH : H.map σ = H) (hN : N.map σ = N) (t c : S)
    (ht : σ t = t+c) :
    (H * IsNilpotent.exp (t • N)).map σ =
      (H * IsNilpotent.exp (t • N)) * IsNilpotent.exp (c • N) := by
  change σ.mapMatrix (H * IsNilpotent.exp (t • N)) = _
  rw [map_mul]
  change H.map σ * (IsNilpotent.exp (t • N)).map σ = _
  rw [hH,map_nilpotent_exponential σ N hn hN t,ht,add_smul,
    IsNilpotent.exp_add_of_commute
      (((Commute.refl N).smul_left t).smul_right c) (hn.smul t) (hn.smul c),mul_assoc]

/-- The residue exponent bounds formal logarithm variation, including
every fixed scalar multiple of the translation. -/
theorem gauge_exponential_variation_bound (σ : S →+* S)
    (H N : Matrix n n S) (q : ℕ) (hNq : N^q = 0)
    (hH : H.map σ = H) (hN : N.map σ = N) (t c : S)
    (ht : σ t = t+c) (hc : σ c = c) :
    (variation σ.mapMatrix)^[q] (H * IsNilpotent.exp (t • N)) = 0 := by
  have hn : IsNilpotent N := ⟨q,hNq⟩
  have hb : σ.mapMatrix (IsNilpotent.exp (c • N)-1) = IsNilpotent.exp (c • N)-1 := by
    rw [map_sub,map_one]
    change (IsNilpotent.exp (c • N)).map σ - 1 = _
    rw [map_nilpotent_exponential σ N hn hN c,hc]
  have ha : variation σ.mapMatrix (H * IsNilpotent.exp (t • N)) =
      (H * IsNilpotent.exp (t • N)) * (IsNilpotent.exp (c • N)-1) := by
    rw [variation]
    change (H * IsNilpotent.exp (t • N)).map σ - _ = _
    rw [gauge_exponential_translation σ H N hn hH hN t c ht,mul_sub,mul_one]
  rw [variation_iterate _ _ _ ha hb q,
    nilpotent_exp_sub_one_pow (c • N) q (by rw [smul_pow,hNq,smul_zero]),mul_zero]

end Matrices
end
end BinomialPowerSums.FormalMonodromy
