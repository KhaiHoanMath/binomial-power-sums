import BinomialPowerSums.ProductLaurentCotangent
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.Finset.Option
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Exterior powers of Kähler differentials on iterated split tori

In the logarithmic frame, a differential form on a product with the punctured
line has a unique tangential part and a unique part divisible by dlog T.
We construct the decomposition inside the exterior powers of the Kähler
module. The coefficient algebra may be arbitrary with a free cotangent
module. Iterating gives logarithmic frames on finite products of punctured
lines.
-/

namespace BinomialPowerSums.ProductLogResidue.SplitLaurent

noncomputable section
open scoped TensorProduct LaurentPolynomial ExteriorAlgebra
open KaehlerDifferential LaurentPolynomial

/-- A wedge either omits the normal direction, or contains it once. -/
private def normalWedgeIndices (ι : Type*) (k : ℕ) :
    Set.powersetCard (Option ι) (k+1) ≃ Set.powersetCard ι (k+1) ⊕ Set.powersetCard ι k := by
  classical
  refine
    { toFun := fun s ↦ if h : none ∈ s.val then
          Sum.inr ⟨s.val.eraseNone, by rw [Set.powersetCard.mem_iff, Finset.card_eraseNone_of_mem h, Set.powersetCard.mem_iff.mp s.property]; omega⟩
        else Sum.inl ⟨s.val.eraseNone, by rw [Set.powersetCard.mem_iff, Finset.card_eraseNone_of_not_mem h, Set.powersetCard.mem_iff.mp s.property]⟩
      invFun := Sum.elim
        (fun s ↦ ⟨s.val.map Function.Embedding.some, by rw [Set.powersetCard.mem_iff, Finset.card_map, Set.powersetCard.mem_iff.mp s.property]⟩)
        (fun s ↦ ⟨s.val.insertNone, by rw [Set.powersetCard.mem_iff, Finset.card_insertNone, Set.powersetCard.mem_iff.mp s.property]⟩)
      left_inv := ?_
      right_inv := ?_ }
  · intro s
    dsimp only
    split_ifs with h
    · exact Subtype.ext ((Finset.insertNone_eraseNone s.val).trans (Finset.insert_eq_of_mem h))
    · exact Subtype.ext ((Finset.map_some_eraseNone s.val).trans (Finset.erase_eq_of_notMem h))
  · rintro (s|s)
    · simp [Finset.eraseNone_map_some]
    · simp

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
local notation "L" => A[T;T⁻¹]
variable {ι : Type*} (b : Module.Basis ι A Ω[A⁄K])

/-- Adjoining an invertible coordinate augments a cotangent basis by the
actual logarithmic differential dT/T. -/
def extendedFrame : Module.Basis (Option ι) L Ω[L⁄K] :=
  (((b.baseChange L).prod (Module.Basis.singleton Unit L)).map (laurentCotangentSplit K A)).reindex
    (Equiv.optionEquivSumPUnit ι).symm

@[simp] theorem extendedFrame_none :
    extendedFrame K A b none = dlogT (A:=A) K := by
  simp [extendedFrame, laurentCotangentSplit_apply]

@[simp] theorem extendedFrame_some (i : ι) :
    extendedFrame K A b (some i) = mapBaseChange K A L (1 ⊗ₜ[A] b i) := by
  simp [extendedFrame, laurentCotangentSplit_apply]

local instance [LinearOrder ι] : LinearOrder (Option ι) := inferInstanceAs (LinearOrder (WithBot ι))

/-- The exterior Kähler powers split over the *actual* Laurent algebra. The
first factor consists of base-changed tangential forms of degree k+1. The
second consists of base-changed tangential forms of degree k, with dlog T
on the left. -/
def exteriorSplit [LinearOrder ι] (k : ℕ) :
    (⋀[L]^(k+1) Ω[L⁄K]) ≃ₗ[L] (L ⊗[A] (⋀[A]^(k+1) Ω[A⁄K])) × (L ⊗[A] (⋀[A]^k Ω[A⁄K])) :=
  ((extendedFrame K A b).exteriorPower (k+1)).repr ≪≫ₗ
    Finsupp.domLCongr (normalWedgeIndices ι k) ≪≫ₗ Finsupp.sumFinsuppLEquivProdFinsupp L ≪≫ₗ
      (((b.exteriorPower (k+1)).baseChange L).repr.symm.prodCongr ((b.exteriorPower k).baseChange L).repr.symm)

/-- Finite Laurent coefficients identify actual Kähler exterior forms with
the two coefficient arrays used by the split logarithmic comparison. -/
def exteriorCoefficients [LinearOrder ι] (k : ℕ) :
    (⋀[L]^(k+1) Ω[L⁄K]) ≃ₗ[A]
      ((ℤ →₀ (⋀[A]^(k+1) Ω[A⁄K])) × (ℤ →₀ (⋀[A]^k Ω[A⁄K]))) :=
  ((exteriorSplit K A b k).restrictScalars A).trans (laurentTensorCoeffs.prodCongr laurentTensorCoeffs)

/-- In the tangential and dlog summands of an actual Kähler differential, the
coefficient of a Laurent function is differentiated along the base and
multiplied by its exponent in the normal direction. -/
theorem oneFormCoefficients_D (p : L) (n : ℤ) :
    (laurentOneFormCoefficients K A (D K L p)).1 n = D K A (p.coeff n) ∧
      (laurentOneFormCoefficients K A (D K L p)).2 n = n • p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, Prod.fst_add, Prod.snd_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      smul_add, hp.1, hp.2, hq.1, hq.2] using And.intro
        (rfl : D K A (p.coeff n) + D K A (q.coeff n) = _) (rfl : n • p.coeff n + n • q.coeff n = _)
  | C_mul_T e a =>
    rw [← laurentCotangentSplit_D_C_mul_T]
    change (laurentTensorCoeffs ((laurentCotangentSplit K A).symm
      (laurentCotangentSplit K A _)).1) n = _ ∧
        ((laurentCotangentSplit K A).symm (laurentCotangentSplit K A _)).2.coeff n = _
    rw [LinearEquiv.symm_apply_apply, laurentTensorCoeffs_tmul, T_apply, ← single_eq_C_mul_T]
    change _ = D K A ((Finsupp.single e a) n) ∧ (e • (Finsupp.single e a) n) = n • (Finsupp.single e a) n
    by_cases he : e = n
    · subst e
      simp
    · simp [he, Finsupp.single_eq_of_ne (Ne.symm he)]

/-- Degree-zero forms are functions and hence have a single Laurent expansion. -/
def zeroFormCoefficients :
    (⋀[L]^0 Ω[L⁄K]) ≃ₗ[K] (ℤ →₀ (⋀[A]^0 Ω[A⁄K])) :=
  ((exteriorPower.zeroEquiv L _).restrictScalars K).trans <|
    (AddMonoidAlgebra.coeffLinearEquiv K).trans <|
      Finsupp.mapRange.linearEquiv ((exteriorPower.zeroEquiv A _).symm.restrictScalars K)

/-- Coordinate algebra of the product of Spec A with m punctured lines. -/
def torusAlgebra : ℕ → CommAlgCat K
  | 0 => CommAlgCat.of K A
  | m+1 => CommAlgCat.of K (torusAlgebra m)[T;T⁻¹]

/-- Logarithmic cotangent frame on an arbitrary finite product, obtained by
pulling back the preceding cotangent frame and adjoining dlog of the new character. -/
def torusFrame {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄K]) :
    (m : ℕ) → Module.Basis (Fin (d+m)) (torusAlgebra K A m) Ω[torusAlgebra K A m⁄K]
  | 0 => b
  | m+1 => (extendedFrame K (torusAlgebra K A m) (torusFrame b m)).reindex (finSuccEquiv (d+m)).symm

/-- The nested arrays for a k-form in m normal logarithmic coordinates.
In degree zero there is only the tangential summand. -/
def coefficientArrays : ℕ → ℕ → ModuleCat K
  | 0, k => ModuleCat.of K (⋀[A]^k Ω[A⁄K])
  | m+1, 0 => ModuleCat.of K (ℤ →₀ (coefficientArrays m 0))
  | m+1, k+1 => ModuleCat.of K
      ((ℤ →₀ (coefficientArrays m (k+1))) × (ℤ →₀ (coefficientArrays m k)))

/-- In every exterior degree, the arrays of the iterated Laurent form model
are the coefficients of the genuine Kähler exterior powers on the product. -/
def torusExteriorCoefficients {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄K]) :
    (m k : ℕ) → (⋀[torusAlgebra K A m]^k Ω[torusAlgebra K A m⁄K]) ≃ₗ[K] coefficientArrays K A m k
  | 0, _ => LinearEquiv.refl _ _
  | m+1, 0 => (zeroFormCoefficients K (torusAlgebra K A m)).trans
      (Finsupp.mapRange.linearEquiv (torusExteriorCoefficients b m 0))
  | m+1, k+1 =>
    ((exteriorCoefficients K (torusAlgebra K A m) (torusFrame K A b m) k).restrictScalars K).trans
      ((Finsupp.mapRange.linearEquiv (torusExteriorCoefficients b m (k+1))).prodCongr
        (Finsupp.mapRange.linearEquiv (torusExteriorCoefficients b m k)))

/-- Laurent coefficients of functions in m successive normal coordinates. -/
def functionArrays : ℕ → ModuleCat K
  | 0 => ModuleCat.of K A
  | m+1 => ModuleCat.of K (ℤ →₀ (functionArrays m))

/-- Tangential and normal coefficients of a one-form, allowing an arbitrary
cotangent module on the original coefficient algebra. -/
def oneFormArrays : ℕ → ModuleCat K
  | 0 => ModuleCat.of K Ω[A⁄K]
  | m+1 => ModuleCat.of K ((ℤ →₀ (oneFormArrays m)) × (ℤ →₀ (functionArrays K A m)))

/-- Expand a genuine regular function in the invertible normal coordinates. -/
def functionCoefficients : (m : ℕ) → (torusAlgebra K A m) ≃ₗ[K] functionArrays K A m
  | 0 => LinearEquiv.refl _ _
  | m+1 => (AddMonoidAlgebra.coeffLinearEquiv K).trans <| Finsupp.mapRange.linearEquiv (functionCoefficients m)

/-- Expand a genuine Kähler one-form in the invertible normal coordinates. -/
def oneFormCoefficients : (m : ℕ) → Ω[torusAlgebra K A m⁄K] ≃ₗ[K] oneFormArrays K A m
  | 0 => LinearEquiv.refl _ _
  | m+1 => ((laurentOneFormCoefficients K (torusAlgebra K A m)).restrictScalars K).trans
      ((Finsupp.mapRange.linearEquiv (oneFormCoefficients m)).prodCongr
        (Finsupp.mapRange.linearEquiv (functionCoefficients K A m)))

private def euler {V : Type*} [AddCommGroup V] [Module K V] : (ℤ →₀ V) →ₗ[K] (ℤ →₀ V) where
  toFun p := Finsupp.onFinset p.support (fun n => n • p n) (fun n h =>
    Finsupp.mem_support_iff.mpr (fun h' => h (by rw [h', smul_zero])))
  map_add' p q := Finsupp.ext (fun n => smul_add n (p n) (q n))
  map_smul' a p := Finsupp.ext (fun n => smul_comm n a (p n))

/-- The degree-zero differential of the iterated Laurent model: differentiate
the tangential coefficients and apply the Euler operator in the new coordinate. -/
def arrayDerivative : (m : ℕ) → functionArrays K A m →ₗ[K] oneFormArrays K A m
  | 0 => (D K A).toLinearMap
  | m+1 => (Finsupp.mapRange.linearMap (arrayDerivative m)).prod (euler K)

/-- For every finite Laurent tower the first differential of the array complex
is the universal Kähler differential, even when the coefficient scheme is
singular and its cotangent module is not free. -/
theorem arrayDerivative_eq_universal : ∀ (m : ℕ) (p : torusAlgebra K A m),
    arrayDerivative K A m (functionCoefficients K A m p) = oneFormCoefficients K A m (D K _ p)
  | 0, _ => rfl
  | m+1, p => by
    apply Prod.ext
    · ext n
      calc
        _ = oneFormCoefficients K A m (D K _ (p.coeff n)) := arrayDerivative_eq_universal m (p.coeff n)
        _ = _ := congrArg (oneFormCoefficients K A m) (oneFormCoefficients_D K (torusAlgebra K A m) p n).1.symm
    · ext n
      change n • functionCoefficients K A m (p.coeff n) =
        functionCoefficients K A m ((laurentOneFormCoefficients K (torusAlgebra K A m) (D K _ p)).2 n)
      rw [(oneFormCoefficients_D K (torusAlgebra K A m) p n).2, map_zsmul]

end
end BinomialPowerSums.ProductLogResidue.SplitLaurent
