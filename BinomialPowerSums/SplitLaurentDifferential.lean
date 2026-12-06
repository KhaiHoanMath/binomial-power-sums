import BinomialPowerSums.SplitLaurentExterior
import BinomialPowerSums.SplitTorusRealization
import Mathlib.Order.Fin.Tuple

/-! # Exterior differentiation on a punctured split product

Write a form as a tangential part plus dlog T wedged on the left with its
normal coefficient. In every degree the two parts of its exterior
derivative are the tangential differential and the Euler derivative of
the first part minus the tangential differential of the second.
-/

namespace BinomialPowerSums.ProductLogResidue.SplitLaurent

noncomputable section
open scoped TensorProduct LaurentPolynomial ExteriorAlgebra Classical
open KaehlerDifferential LaurentPolynomial RelativeTopDeRham

variable {d k : ℕ} {K A : Type*} [Field K] [CommRing A] [Algebra K A]
local notation "L" => A[T;T⁻¹]

/-- The new normal direction is first in the ordered logarithmic frame. -/
def orderedFrame (b : Module.Basis (Fin d) A Ω[A⁄K]) : Module.Basis (Fin (d+1)) L Ω[L⁄K] :=
  (extendedFrame K A b).reindex (finSuccEquiv d).symm

/-- The dual vector fields are the coordinates of the universal derivation. -/
def frameDerivative (b : Module.Basis (Fin d) A Ω[A⁄K]) (i : Fin d) : Derivation K A A :=
  (b.coord i).compDer (D K A)

theorem frameDerivative_normal (b : Module.Basis (Fin d) A Ω[A⁄K]) (p : L) (n : ℤ) :
    (frameDerivative (orderedFrame b) 0 p).coeff n = n • p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_add, hp, hq]
  | C_mul_T e a =>
    change ((orderedFrame b).repr (D K L _) 0).coeff n = _
    rw [← laurentCotangentSplit_D_C_mul_T]
    simp only [orderedFrame, extendedFrame, Module.Basis.repr_reindex_apply,
      Equiv.symm_symm, finSuccEquiv_zero, Equiv.optionEquivSumPUnit_none,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Module.Basis.prod_repr_inr,
      Module.Basis.singleton_repr]
    rw [← single_eq_C_mul_T]
    change e • (Finsupp.single e a) n = n • (Finsupp.single e a) n
    by_cases he : e = n
    · rw [he]
    · rw [Finsupp.single_eq_of_ne (Ne.symm he), smul_zero, smul_zero]

theorem frameDerivative_tangent (b : Module.Basis (Fin d) A Ω[A⁄K]) (i : Fin d) (p : L) (n : ℤ) :
    (frameDerivative (orderedFrame b) i.succ p).coeff n = frameDerivative b i (p.coeff n) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T e a =>
    change ((orderedFrame b).repr (D K L _) i.succ).coeff n = _
    rw [← laurentCotangentSplit_D_C_mul_T]
    simp only [orderedFrame, extendedFrame, Module.Basis.repr_reindex_apply,
      Equiv.symm_symm, finSuccEquiv_succ, Equiv.optionEquivSumPUnit_some,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Module.Basis.prod_repr_inl,
      Module.Basis.baseChange_repr_tmul]
    rw [← single_eq_C_mul_T]
    change (b.repr (D K A a) i) • (T e : L).coeff n = frameDerivative b i ((Finsupp.single e a) n)
    rw [T_apply]
    by_cases he : e = n
    · subst e
      simp [frameDerivative, Module.Basis.coord_apply]
    · simp [he, Finsupp.single_eq_of_ne (Ne.symm he)]

/-- Shift all tangential indices by one, omitting the new normal direction. -/
def tangentTuple (s : Fin k ↪o Fin d) : Fin k ↪o Fin (d+1) := s.trans (Fin.succOrderEmb d)

/-- Prepend the new normal direction to an ordered wedge. -/
def normalTuple (s : Fin k ↪o Fin d) : Fin (k+1) ↪o Fin (d+1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i => (s i).succ))
    (Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp s.strictMono⟩)

private theorem omit_normal_zero (s : Fin (k+1) ↪o Fin d) :
    omitDirection (normalTuple s) 0 = tangentTuple s := by
  apply DFunLike.ext
  intro i
  change Fin.cons (α := fun _ : Fin (k+2) => Fin (d+1)) 0 (fun i => (s i).succ) ((0 : Fin (k+2)).succAbove i) = (s i).succ
  simp

private theorem omit_normal_succ (s : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) :
    omitDirection (normalTuple s) i.succ = normalTuple (omitDirection s i) := by
  apply DFunLike.ext
  intro j
  induction j using Fin.cases with
  | zero =>
    change Fin.cons (α := fun _ : Fin (k+2) => Fin (d+1)) 0 (fun j => (s j).succ) (i.succ.succAbove 0) = 0
    simp
  | succ j =>
    change Fin.cons (α := fun _ : Fin (k+2) => Fin (d+1)) 0 (fun j => (s j).succ) (i.succ.succAbove j.succ) = (s (i.succAbove j)).succ
    simp

/-- Every positive-degree ordered wedge is uniquely determined by the
directions after the split normal direction is omitted or prepended. -/
private theorem tuple_cases (s : Fin (k+1) ↪o Fin (d+1)) :
    (∃ t, s = tangentTuple t) ∨ (∃ t, s = normalTuple t) := by
  by_cases h : s 0 = 0
  · right
    have hn (i : Fin k) : s i.succ ≠ 0 :=
      ne_of_gt (by simpa [h] using s.strictMono i.succ_pos)
    let t := OrderEmbedding.ofStrictMono (fun i => (s i.succ).pred (hn i))
      (Fin.strictMono_pred_comp hn (s.strictMono.comp Fin.strictMono_succ))
    refine ⟨t, DFunLike.ext _ _ (fun i => ?_)⟩
    induction i using Fin.cases with
    | zero => exact h
    | succ i => exact (Fin.succ_pred (s i.succ) (hn i)).symm
  · left
    have hn (i : Fin (k+1)) : s i ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Fin.pos_of_ne_zero h) (s.monotone (Fin.zero_le i)))
    let t := OrderEmbedding.ofStrictMono (fun i => (s i).pred (hn i)) (Fin.strictMono_pred_comp hn s.strictMono)
    exact ⟨t, DFunLike.ext _ _ (fun i => (Fin.succ_pred (s i) (hn i)).symm)⟩

/-- Laurent coefficients on a tangential ordered wedge. -/
def tangentCoefficient (w : CoordinateForm (d+1) k L) (n : ℤ) : CoordinateForm d k A :=
  fun s => (w (tangentTuple s)).coeff n

/-- Laurent coefficients on a normal ordered wedge. -/
def normalCoefficient (w : CoordinateForm (d+1) (k+1) L) (n : ℤ) : CoordinateForm d k A :=
  fun s => (w (normalTuple s)).coeff n

/-- The two coefficient families detect equality of positive-degree forms. -/
theorem ext_of_components {v w : CoordinateForm (d+1) (k+1) L}
    (ht : ∀ n, tangentCoefficient v n = tangentCoefficient w n)
    (hn : ∀ n, normalCoefficient v n = normalCoefficient w n) : v = w := by
  funext s
  obtain ⟨t,rfl⟩ | ⟨t,rfl⟩ := tuple_cases s
  · ext n
    exact congrFun (ht n) t
  · ext n
    exact congrFun (hn n) t

private theorem coeff_sum {ι : Type*} (S : Finset ι) (f : ι → L) (n : ℤ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha]

/-- On functions there is no incoming normal component. -/
private theorem coordinateD_normal_function (b : Module.Basis (Fin d) A Ω[A⁄K])
    (w : CoordinateForm (d+1) 0 L) (n : ℤ) :
    normalCoefficient (coordinateD (frameDerivative (orderedFrame b)) w) n = n • tangentCoefficient w n := by
  funext s
  change (∑ i : Fin 1, (-1:ℤ)^i.val • frameDerivative (orderedFrame b) (normalTuple s i)
    (w (omitDirection (normalTuple s) i))).coeff n = n • (w (tangentTuple s)).coeff n
  rw [Fin.sum_univ_one]
  change ((1:ℤ) • frameDerivative (orderedFrame b) 0 _).coeff n = _
  rw [one_smul, frameDerivative_normal]
  have h : omitDirection (normalTuple s) 0 = tangentTuple s := DFunLike.ext _ _ (fun i => Fin.elim0 i)
  rw [h]

/-- The tangential component of the exterior differential acts coefficientwise. -/
theorem coordinateD_tangent (b : Module.Basis (Fin d) A Ω[A⁄K])
    (w : CoordinateForm (d+1) k L) (n : ℤ) :
    tangentCoefficient (coordinateD (frameDerivative (orderedFrame b)) w) n =
      coordinateD (frameDerivative b) (tangentCoefficient w n) := by
  funext s
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative (orderedFrame b) (s i).succ
    (w (omitDirection (tangentTuple s) i))).coeff n = _
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (-1:ℤ)^i.val • (frameDerivative (orderedFrame b) (s i).succ _).coeff n = _
  rw [frameDerivative_tangent]
  rfl

/-- The normal component is the Euler derivative minus the tangential
derivative of the normal coefficient, in every positive input degree. -/
theorem coordinateD_normal (b : Module.Basis (Fin d) A Ω[A⁄K])
    (w : CoordinateForm (d+1) (k+1) L) (n : ℤ) :
    normalCoefficient (coordinateD (frameDerivative (orderedFrame b)) w) n =
      n • tangentCoefficient w n - coordinateD (frameDerivative b) (normalCoefficient w n) := by
  funext s
  change (∑ i : Fin (k+2), (-1:ℤ)^i.val • frameDerivative (orderedFrame b) (normalTuple s i)
    (w (omitDirection (normalTuple s) i))).coeff n = _
  rw [coeff_sum, Fin.sum_univ_succ]
  change (1:ℤ) • (frameDerivative (orderedFrame b) 0 (w (omitDirection (normalTuple s) 0))).coeff n +
    (∑ i : Fin (k+1), (-1:ℤ)^(i.val+1) • (frameDerivative (orderedFrame b) (s i).succ
      (w (omitDirection (normalTuple s) i.succ))).coeff n) = _
  rw [one_smul, omit_normal_zero, frameDerivative_normal]
  change _ + _ = n • (w (tangentTuple s)).coeff n - ∑ i : Fin (k+1),
    (-1:ℤ)^i.val • frameDerivative b (s i) ((w (normalTuple (omitDirection s i))).coeff n)
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [omit_normal_succ, frameDerivative_tangent, pow_succ]
  simp

/-- Ordered wedge coefficients on the actual exterior Kähler module. -/
def formCoordinates (b : Module.Basis (Fin d) A Ω[A⁄K]) (k : ℕ) :
    (⋀[A]^k Ω[A⁄K]) ≃ₗ[A] CoordinateForm d k A :=
  ((b.exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm).equivFun

/-- Exterior differentiation in a closed coframe, written on genuine
Kähler exterior powers. Its value on coefficient times a basis wedge is
verified below by expansion of the coordinate determinant. -/
def frameExteriorD (b : Module.Basis (Fin d) A Ω[A⁄K]) (k : ℕ) :
    (⋀[A]^k Ω[A⁄K]) →ₗ[K] (⋀[A]^(k+1) Ω[A⁄K]) :=
  (((formCoordinates b (k+1)).symm.toLinearMap.restrictScalars K).comp
    (coordinateD (frameDerivative b))).comp ((formCoordinates b k).toLinearMap.restrictScalars K)

private theorem frameExteriorD_coords (b : Module.Basis (Fin d) A Ω[A⁄K]) (w : ⋀[A]^k Ω[A⁄K]) :
    formCoordinates b (k+1) (frameExteriorD b k w) =
      coordinateD (frameDerivative b) (formCoordinates b k w) :=
  (formCoordinates b (k+1)).apply_symm_apply _

private theorem formCoordinates_wedge (b : Module.Basis (Fin d) A Ω[A⁄K]) (v : Fin k → Ω[A⁄K])
    (s : Fin k ↪o Fin d) :
    formCoordinates b k (exteriorPower.ιMulti A k v) s = (Matrix.of fun i j => b.coord (s j) (v i)).det := by
  simp only [formCoordinates, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply]

private theorem formCoordinates_basis (b : Module.Basis (Fin d) A Ω[A⁄K]) (u s : Fin k ↪o Fin d) :
    formCoordinates b k (exteriorPower.ιMulti A k (fun i => b (u i))) s = if u = s then 1 else 0 := by
  classical
  let c := (b.exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have h : c u = exteriorPower.ιMulti A k (fun i => b (u i)) := by
    simp only [c, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply, Function.comp_def]
  rw [← h]
  exact c.equivFun_self _ _

/-- On coefficients times ordered frame wedges, the operator is precisely
the universal Kähler differential wedged on the left. These forms span the
exterior power over the ground field as the coefficient varies. -/
theorem frameExteriorD_basis_wedge (b : Module.Basis (Fin d) A Ω[A⁄K]) (a : A) (u : Fin k ↪o Fin d) :
    frameExteriorD b k (a • exteriorPower.ιMulti A k (fun i => b (u i))) =
      exteriorPower.ιMulti A (k+1) (Fin.cons (D K A a) (fun i => b (u i))) := by
  classical
  let v := fun i => b (u i)
  apply (formCoordinates b (k+1)).injective
  rw [frameExteriorD_coords]
  ext s
  rw [formCoordinates_wedge, Matrix.det_succ_row_zero]
  change (∑ i : Fin (k+1), (-1:ℤ)^i.val • frameDerivative b (s i)
    (formCoordinates b k (a • exteriorPower.ιMulti A k v) (omitDirection s i))) = _
  apply Finset.sum_congr rfl
  intro i _
  have hminor : ((Matrix.of fun r q => b.coord (s q)
      (Fin.cons (α := fun _ : Fin (k+1) => Ω[A⁄K]) (D K A a) v r)).submatrix
        Fin.succ i.succAbove).det = formCoordinates b k (exteriorPower.ιMulti A k v) (omitDirection s i) := by
    rw [formCoordinates_wedge]
    congr 1
  rw [hminor, Matrix.of_apply, Fin.cons_zero, map_smul, Pi.smul_apply, smul_eq_mul,
    formCoordinates_basis, zsmul_eq_mul]
  by_cases he : u = omitDirection s i <;> simp [he, frameDerivative]

/-- Leibniz on a coefficient times an arbitrary decomposable wedge. The
first term is the universal derivative of the coefficient, wedged on the left. -/
theorem frameExteriorD_smul_wedge (b : Module.Basis (Fin d) A Ω[A⁄K]) (a : A) (v : Fin k → Ω[A⁄K]) :
    frameExteriorD b k (a • exteriorPower.ιMulti A k v) =
      exteriorPower.ιMulti A (k+1) (Fin.cons (D K A a) v) + a • frameExteriorD b k (exteriorPower.ιMulti A k v) := by
  apply (formCoordinates b (k+1)).injective
  simp only [map_add, map_smul, frameExteriorD_coords]
  funext s
  change coordinateD (frameDerivative b) (fun t => a * formCoordinates b k (exteriorPower.ιMulti A k v) t) s =
    formCoordinates b (k+1) (exteriorPower.ιMulti A (k+1) _) s + _
  rw [coordinateD_mul, formCoordinates_wedge, Matrix.det_succ_row_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hminor : ((Matrix.of fun r q => b.coord (s q)
      (Fin.cons (α := fun _ : Fin (k+1) => Ω[A⁄K]) (D K A a) v r)).submatrix
        Fin.succ i.succAbove).det = formCoordinates b k (exteriorPower.ιMulti A k v) (omitDirection s i) := by
    rw [formCoordinates_wedge]
    congr 1
  rw [hminor, Matrix.of_apply, Fin.cons_zero, zsmul_eq_mul, mul_assoc]
  simp [frameDerivative]

private theorem frameExteriorD_squared (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (w : ⋀[A]^k Ω[A⁄K]) :
    frameExteriorD b (k+1) (frameExteriorD b k w) = 0 := by
  apply (formCoordinates b (k+2)).injective
  rw [frameExteriorD_coords, frameExteriorD_coords, coordinateD_squared _ hb, map_zero]

private theorem exact_wedge_closed (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) :
    ∀ (k : ℕ) (f : Fin k → A), frameExteriorD b k (exteriorPower.ιMulti A k (fun i => D K A (f i))) = 0
  | 0, f => by
    apply (formCoordinates b 1).injective
    rw [frameExteriorD_coords, map_zero]
    funext s
    change (∑ i : Fin 1, (-1:ℤ)^i.val • frameDerivative b (s i)
      (formCoordinates b 0 (exteriorPower.ιMulti A 0 _) (omitDirection s i))) = 0
    simp [formCoordinates_wedge]
  | k+1, f => by
    let v := fun i : Fin k => D K A (f i.succ)
    have hv : (fun i => D K A (f i)) = Fin.cons (D K A (f 0)) v :=
      funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    have h := frameExteriorD_smul_wedge b (f 0) v
    rw [exact_wedge_closed b hb k (fun i => f i.succ), smul_zero, add_zero] at h
    rw [hv, ← h, frameExteriorD_squared b hb]

/-- On every Kähler generator a₀ da₁∧⋯∧daₖ the operator gives
da₀∧da₁∧⋯∧daₖ. This verifies the de Rham formula without assuming
a comparison with a pre-existing differential on these charts. -/
theorem frameExteriorD_exact_generator (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (a : A) (f : Fin k → A) :
    frameExteriorD b k (a • exteriorPower.ιMulti A k (fun i => D K A (f i))) =
      exteriorPower.ιMulti A (k+1) (Fin.cons (D K A a) (fun i => D K A (f i))) := by
  rw [frameExteriorD_smul_wedge, exact_wedge_closed b hb, smul_zero, add_zero]

/-- Extending a commuting frame by a normal character preserves commutation
of its dual vector fields, including across old and new directions. -/
theorem orderedFrame_commutes (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) :
    ∀ i j, Function.Commute (frameDerivative (orderedFrame b) i) (frameDerivative (orderedFrame b) j) := by
  intro i j p
  ext n
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rw [frameDerivative_normal, frameDerivative_tangent, frameDerivative_tangent,
        frameDerivative_normal, map_zsmul]
  | succ i =>
    induction j using Fin.cases with
    | zero => rw [frameDerivative_tangent, frameDerivative_normal, frameDerivative_normal,
        frameDerivative_tangent, map_zsmul]
    | succ j => simp only [frameDerivative_tangent]; exact hb i j _

/-- The exterior operator squares to zero in every degree throughout the
Laurent tower whenever the original dual vector fields commute. -/
theorem torusExteriorD_squared (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (m k : ℕ)
    (w : ⋀[torusAlgebra K A m]^k Ω[torusAlgebra K A m⁄K]) :
    frameExteriorD (torusFrame K A b m) (k+1) (frameExteriorD (torusFrame K A b m) k w) = 0 := by
  have hm (n : ℕ) : ∀ i j, Function.Commute (frameDerivative (torusFrame K A b n) i)
      (frameDerivative (torusFrame K A b n) j) := by
    induction n with
    | zero => exact hb
    | succ _ ih => exact orderedFrame_commutes _ ih
  apply (formCoordinates (torusFrame K A b m) (k+2)).injective
  rw [frameExteriorD_coords, frameExteriorD_coords, coordinateD_squared _ (hm m), map_zero]

/-- In every positive degree, the actual Kähler exterior operator satisfies
the tangential and normal formulas of the punctured split complex. -/
theorem exteriorD_laurent_components (b : Module.Basis (Fin d) A Ω[A⁄K])
    (w : ⋀[L]^(k+1) Ω[L⁄K]) (n : ℤ) :
    let f := formCoordinates (orderedFrame b) (k+1) w
    let df := formCoordinates (orderedFrame b) (k+2) (frameExteriorD (orderedFrame b) (k+1) w)
    tangentCoefficient df n = coordinateD (frameDerivative b) (tangentCoefficient f n) ∧
      normalCoefficient df n = n • tangentCoefficient f n - coordinateD (frameDerivative b) (normalCoefficient f n) := by
  dsimp only
  rw [frameExteriorD_coords]
  exact ⟨coordinateD_tangent _ _ _, coordinateD_normal _ _ _⟩

private def tupleEquiv (d k : ℕ) : (Fin (k+1) ↪o Fin d) ⊕ (Fin k ↪o Fin d) ≃
    (Fin (k+1) ↪o Fin (d+1)) :=
  Equiv.ofBijective (Sum.elim tangentTuple normalTuple) ⟨by
    rintro (s|s) (t|t) h
    · exact congrArg Sum.inl <| DFunLike.ext _ _ fun i =>
        Fin.succ_injective _ (congrArg (fun e : Fin (k+1) ↪o Fin (d+1) => e i) h)
    · exact (Fin.succ_ne_zero _ (congrArg (fun e : Fin (k+1) ↪o Fin (d+1) => e 0) h)).elim
    · exact (Fin.succ_ne_zero _ (congrArg (fun e : Fin (k+1) ↪o Fin (d+1) => e 0) h.symm)).elim
    · exact congrArg Sum.inr <| DFunLike.ext _ _ fun i =>
        Fin.succ_injective _ (congrArg (fun e : Fin (k+1) ↪o Fin (d+1) => e i.succ) h),
    fun s => by
      obtain ⟨t,rfl⟩ | ⟨t,rfl⟩ := tuple_cases s
      · exact ⟨Sum.inl t, rfl⟩
      · exact ⟨Sum.inr t, rfl⟩⟩

private def splitTuples (d k : ℕ) : CoordinateForm (d+1) (k+1) L ≃ₗ[K]
    CoordinateForm d (k+1) L × CoordinateForm d k L where
  toFun w := (w ∘ tangentTuple, w ∘ normalTuple)
  invFun p s := Sum.elim p.1 p.2 ((tupleEquiv d k).symm s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by
    funext s
    obtain ⟨t,rfl⟩ | ⟨t,rfl⟩ := tuple_cases s
    · change Sum.elim _ _ ((tupleEquiv d k).symm ((tupleEquiv d k) (.inl t))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change Sum.elim _ _ ((tupleEquiv d k).symm ((tupleEquiv d k) (.inr t))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv p := by
    apply Prod.ext
    · funext t
      change Sum.elim _ _ ((tupleEquiv d k).symm ((tupleEquiv d k) (.inl t))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · funext t
      change Sum.elim _ _ ((tupleEquiv d k).symm ((tupleEquiv d k) (.inr t))) = _
      rw [Equiv.symm_apply_apply]
      rfl

/-- Finite lists of Laurent coefficients have a common finite support. -/
private def collect (I : Type*) [Fintype I] : (I → L) ≃ₗ[K] (ℤ →₀ I → A) where
  toFun f := Finsupp.onFinset (Finset.univ.biUnion fun i => (f i).coeff.support)
    (fun n i => (f i).coeff n) (fun n hn => by
      contrapose! hn
      funext i
      exact Finsupp.notMem_support_iff.mp fun h => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
  invFun g i := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun w : I → A => w i) rfl g)
  map_add' _ _ := Finsupp.ext fun _ => rfl
  map_smul' _ _ := Finsupp.ext fun _ => rfl
  left_inv _ := funext fun _ => AddMonoidAlgebra.ext (Finsupp.ext fun _ => rfl)
  right_inv _ := Finsupp.ext fun _ => rfl

/-- Split a Laurent coordinate form into the exact two finite arrays used by
the punctured chart. Every coefficient pair comes from a unique form. -/
def splitCoordinates (d k : ℕ) : CoordinateForm (d+1) (k+1) L ≃ₗ[K]
    (ℤ →₀ CoordinateForm d (k+1) A) × (ℤ →₀ CoordinateForm d k A) := by
  letI := Fintype.ofFinite (Fin (k+1) ↪o Fin d)
  letI := Fintype.ofFinite (Fin k ↪o Fin d)
  exact (splitTuples d k).trans ((collect (K:=K) _).prodCongr (collect (K:=K) _))

private theorem splitCoordinates_fst (w : CoordinateForm (d+1) (k+1) L) (n : ℤ) :
    (splitCoordinates (K:=K) d k w).1 n = tangentCoefficient w n := rfl

private theorem splitCoordinates_snd (w : CoordinateForm (d+1) (k+1) L) (n : ℤ) :
    (splitCoordinates (K:=K) d k w).2 n = normalCoefficient w n := rfl

private def zeroTuples (d : ℕ) : CoordinateForm (d+1) 0 L ≃ₗ[K] CoordinateForm d 0 L where
  toFun w s := w (tangentTuple s)
  invFun w _ := w OrderEmbedding.ofIsEmpty
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := funext fun _ => congrArg w (DFunLike.ext _ _ fun i => Fin.elim0 i)
  right_inv w := funext fun _ => congrArg w (DFunLike.ext _ _ fun i => Fin.elim0 i)

section Polar

open Iterated RelativePeriodAlgebra
variable {t c : ℕ} (B : MvPolynomial (Index t c) K)
private abbrev polarFrame := (cotangentBasis B).reindex finSumFinEquiv
local notation "R" => OpenRing B
local notation "S" => (OpenRing B)[T;T⁻¹]

private theorem polarFrameDerivative (i : Fin (t+c)) :
    frameDerivative (polarFrame B) i = fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i) := by
  apply Derivation.ext
  intro p
  change (polarFrame B).repr (D K R p) i = _
  simpa only [polarFrame, Module.Basis.repr_reindex_apply, Module.Basis.coord_apply] using
    cotangent_coord_D B (finSumFinEquiv.symm i) p

/-- On the finite product of the polar open with normal tori, the ordered
frame on every factor is closed and its exterior operator squares to zero. -/
theorem polarTorusExteriorD_squared (m k : ℕ) (w : ⋀[torusAlgebra K R m]^k Ω[torusAlgebra K R m⁄K]) :
    frameExteriorD (torusFrame K R (polarFrame B) m) (k+1) (frameExteriorD (torusFrame K R (polarFrame B) m) k w) = 0 :=
  torusExteriorD_squared _ (fun i j => by rw [polarFrameDerivative, polarFrameDerivative]; exact fiber_fiber_commute _ _ _) m k w

variable [Differential K]

/-- In positive degree, a genuine exterior form on the product of the polar
open with the punctured line is the pair of arrays in its chart complex. -/
def polarExteriorToPunctured (k : ℕ) : (⋀[S]^(k+1) Ω[S⁄K]) ≃ₗ[K] (polarComplex B).punctured.X (k : ℤ) :=
  ((formCoordinates (orderedFrame (polarFrame B)) (k+1)).restrictScalars K).trans (splitCoordinates _ k)

/-- The comparison with the punctured chart over the paper's polar open
commutes with exterior differentiation in all positive input degrees. -/
theorem polarExteriorToPunctured_d (k : ℕ) (w : ⋀[S]^(k+1) Ω[S⁄K]) :
    polarExteriorToPunctured B (k+1) (frameExteriorD (orderedFrame (polarFrame B)) (k+1) w) =
      (polarComplex B).punctured.d k (polarExteriorToPunctured B k w) := by
  apply Prod.ext
  · apply Finsupp.ext
    intro n
    funext s
    change (tangentCoefficient (formCoordinates (orderedFrame (polarFrame B)) _ (frameExteriorD (orderedFrame (polarFrame B)) _ w)) n) s =
      affineD B (k+1) (tangentCoefficient (formCoordinates (orderedFrame (polarFrame B)) _ w) n) s
    rw [(exteriorD_laurent_components (polarFrame B) w n).1]
    simp only [affineD, (funext (polarFrameDerivative B))]
  · apply Finsupp.ext
    intro n
    funext s
    change (normalCoefficient (formCoordinates (orderedFrame (polarFrame B)) _ (frameExteriorD (orderedFrame (polarFrame B)) _ w)) n) s =
      (n : K) • (tangentCoefficient (formCoordinates (orderedFrame (polarFrame B)) _ w) n) s -
        affineD B k (normalCoefficient (formCoordinates (orderedFrame (polarFrame B)) _ w) n) s
    rw [(exteriorD_laurent_components (polarFrame B) w n).2]
    simp only [affineD, (funext (polarFrameDerivative B)), Pi.sub_apply, Pi.smul_apply, Int.cast_smul_eq_zsmul]

/-- Degree-zero counterpart of the punctured-chart comparison. The summand
with a negative-degree tangential coefficient is the zero module. -/
def polarFunctionsToPunctured : (⋀[S]^0 Ω[S⁄K]) ≃ₗ[K] (polarComplex B).punctured.X (-1) := by
  letI := Fintype.ofFinite (Fin 0 ↪o Fin (t+c))
  exact ((formCoordinates (orderedFrame (polarFrame B)) 0).restrictScalars K).trans <|
    (zeroTuples (t+c)).trans <| (collect _).trans (LinearEquiv.prodUnique (M₂ := ℤ →₀ PUnit)).symm

/-- The degree-zero square of the same chain comparison. -/
theorem polarFunctionsToPunctured_d (w : ⋀[S]^0 Ω[S⁄K]) :
    polarExteriorToPunctured B 0 (frameExteriorD (orderedFrame (polarFrame B)) 0 w) =
      (polarComplex B).punctured.d (-1) (polarFunctionsToPunctured B w) := by
  let b := orderedFrame (polarFrame B)
  apply Prod.ext
  · apply Finsupp.ext
    intro n
    funext s
    change tangentCoefficient (formCoordinates b 1 (frameExteriorD b 0 w)) n s =
      affineD B 0 (tangentCoefficient (formCoordinates b 0 w) n) s
    rw [frameExteriorD_coords, coordinateD_tangent]
    simp only [affineD, funext (polarFrameDerivative B)]
  · apply Finsupp.ext
    intro n
    funext s
    change normalCoefficient (formCoordinates b 1 (frameExteriorD b 0 w)) n s =
      (n : K) • tangentCoefficient (formCoordinates b 0 w) n s - 0
    rw [frameExteriorD_coords, coordinateD_normal_function, sub_zero, Int.cast_smul_eq_zsmul]
    rfl

end Polar

end
end BinomialPowerSums.ProductLogResidue.SplitLaurent
