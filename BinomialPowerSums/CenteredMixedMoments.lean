import BinomialPowerSums.MixedProductMoments
import BinomialPowerSums.CenteredMomentRows
import BinomialPowerSums.CertificateSupport
import BinomialPowerSums.NegativeKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Finset.Sort

/-! # Evaluation of the centered vertical integrals in Proposition A.4

The phase contributed by a row is independent of the column. For odd row
lengths the square of the sine is negative, so that the successive columns
use powers of the negative node. Pairing positive and negative ordinates
gives twice the real half-line moments, multiplied by the row phase.
-/

namespace BinomialPowerSums.MixedMoments

open Finset Matrix MeasureTheory
open scoped Real

noncomputable section

def centeredIntegrand (r h c δ k : ℕ) (y : ℝ) : ℂ :=
  row h (center h y)^r * Complex.cos (π * center h y)^c /
    Complex.sin (π * center h y)^(δ+2*k)

def evenRow (r δ a : ℕ) (y : ℝ) :=
  products r (fun k ↦ ((k:ℝ)+1/2)^2) a (y^2) * evenWeight δ y

def oddRow (r δ c a : ℕ) (y : ℝ) :=
  products r (fun k ↦ ((k:ℝ)+1)^2) a (y^2) * oddWeight r δ c y

def evenPhase (r δ a : ℕ) : ℂ :=
  ((-1:ℂ)^a)^r / (-((-1:ℂ)^a))^δ

def oddPhase (r δ c a : ℕ) : ℂ :=
  ((-1:ℂ)^a * Complex.I)^r * (-((-1:ℂ)^a))^c / (-((-1:ℂ)^a) * Complex.I)^δ

private theorem split_kernel (z s : ℂ) (δ k : ℕ) :
    z / s^(δ+2*k) = z / s^δ * ((s^2)⁻¹)^k := by
  rw [pow_add,pow_mul,div_eq_mul_inv,div_eq_mul_inv,mul_inv,inv_pow,mul_assoc]

private theorem sign_sq (a : ℕ) : (-((-1:ℂ)^a))^2 = 1 := by
  rw [neg_sq,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem centered_even (r a δ k : ℕ) (y : ℝ) :
    centeredIntegrand r (2*a) 0 δ k y =
      evenPhase r δ a * ((evenRow r δ a y * evenNode y ^ k : ℝ):ℂ) := by
  have he : ((Complex.sin (π * center (2*a) y)^2)⁻¹) = (evenNode y : ℂ) := by
    rw [sin_even,mul_pow,sign_sq,one_mul]
    unfold evenNode
    simp
  rw [centeredIntegrand,split_kernel,he,row_even,sin_even,pow_zero,mul_one]
  unfold evenPhase evenRow products evenWeight
  push_cast
  simp only [mul_pow,prod_pow,div_eq_mul_inv,mul_inv]
  ring

theorem centered_odd (r a c δ k : ℕ) (y : ℝ) :
    centeredIntegrand r (2*a+1) c δ k y =
      oddPhase r δ c a * ((oddRow r δ c a y * oddNode y ^ k : ℝ):ℂ) := by
  have he : ((Complex.sin (π * center (2*a+1) y)^2)⁻¹) = (oddNode y : ℂ) := by
    rw [sin_odd,mul_pow,mul_pow,sign_sq,Complex.I_sq,one_mul,neg_one_mul,inv_neg]
    unfold oddNode
    simp
  rw [centeredIntegrand,split_kernel,he,row_odd,sin_odd,cos_odd]
  unfold oddPhase oddRow products oddWeight
  push_cast
  simp only [mul_pow,prod_pow,div_eq_mul_inv,mul_inv]
  ring

private theorem neg_power_mod (n : ℕ) : (-1:ℝ)^n = (-1:ℝ)^(n%2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add,pow_mul]
  norm_num

private theorem odd_row_reflection {r δ : ℕ} (hr : r % 2 = δ % 2) (c a k : ℕ) (y : ℝ) :
    oddRow r δ c a (-y) * oddNode (-y)^k = oddRow r δ c a y * oddNode y^k := by
  have hsign : (-1:ℝ)^r = (-1:ℝ)^δ := by rw [neg_power_mod r,neg_power_mod δ,hr]
  have hw : oddWeight r δ c (-y) = oddWeight r δ c y := by
    simp only [oddWeight,mul_neg,Real.cosh_neg,Real.sinh_neg]
    rw [neg_pow,neg_pow (Real.sinh _),hsign,mul_assoc]
    rw [mul_div_mul_left _ _ (pow_ne_zero δ (by norm_num : (-1:ℝ) ≠ 0))]
  simp only [oddRow,hw,neg_sq,oddNode,mul_neg,Real.sinh_neg]

private theorem pair_halves (G : ℝ → ℂ) (f : ℝ → ℝ) (K : ℂ)
    (hg : ∀ y, G y = K * (f y : ℂ)) (hf : ∀ y, f (-y) = f y) :
    (∫ y, G y) = (2*K) * ((∫ y in Set.Ioi (0:ℝ), f y : ℝ):ℂ) := by
  have he : G = fun y ↦ K * (f |y| : ℂ) := by
    funext y
    rw [hg]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy,hf]
  rw [he,integral_const_mul,integral_complex_ofReal,integral_comp_abs]
  push_cast
  ring

open RationalCertificate NegativeKernel

theorem risingRows_center (r h c δ k : ℕ) (y : ℝ) :
    integrand (risingRows r h) c (δ+2*k) (((-((h:ℝ)+1)/2:ℝ):ℂ) + y*Complex.I) =
    centeredIntegrand r h c δ k y := by
  have hp (z : ℂ) : Polynomial.aeval z (risingRows r h) = row h z ^ r := by
    simp only [risingRows, row, map_prod, map_pow, map_add, Polynomial.aeval_X, map_natCast, prod_pow]
  rw [integrand,hp,kernel,centeredIntegrand,center, ← mul_div_assoc]
  simp

/-- Evaluation on the center of an even row. Its cosine exponent must be zero. -/
theorem vertical_even_center (r a δ k : ℕ) :
    vertical (risingRows r (2*a)) 0 (δ+2*k) (-(((2*a:ℕ):ℝ)+1)/2) =
      (2 * evenPhase r δ a) *
      ((∫ y in Set.Ioi (0:ℝ), evenRow r δ a y * evenNode y ^ k : ℝ):ℂ) := by
  unfold vertical
  apply pair_halves
  · intro y
    rw [risingRows_center,centered_even]
  · intro y
    simp [evenRow,evenWeight,evenNode]

/-- Evaluation on the center of an odd row. The congruence of the exponents
makes the real integrand even in the ordinate. -/
theorem vertical_odd_center (r a c δ k : ℕ) (hr : r % 2 = δ % 2) :
    vertical (risingRows r (2*a+1)) c (δ+2*k) (-(((2*a+1:ℕ):ℝ)+1)/2) =
      (2 * oddPhase r δ c a) *
      ((∫ y in Set.Ioi (0:ℝ), oddRow r δ c a y * oddNode y ^ k : ℝ):ℂ) := by
  unfold vertical
  apply pair_halves
  · intro y
    rw [risingRows_center,centered_odd]
  · exact odd_row_reflection hr c a k

section Rows

variable {m n : ℕ}

/-- Unfold the half-lengths to recover the row indices. -/
def heights (a : Fin m → ℕ) (b : Fin n → ℕ) : Index m n → ℕ :=
  Sum.elim (fun i ↦ 2*a i) (fun j ↦ 2*b j+1)

private def phase (a : Fin m → ℕ) (b : Fin n → ℕ) (r δ c : ℕ) : Index m n → ℂ :=
  Sum.elim (fun i ↦ 2 * evenPhase r δ (a i)) (fun j ↦ 2 * oddPhase r δ c (b j))

private theorem phase_ne_zero (a : Fin m → ℕ) (b : Fin n → ℕ) (r δ c : ℕ)
    (i : Index m n) : phase a b r δ c i ≠ 0 := by
  cases i <;> simp [phase,evenPhase,oddPhase,Complex.I_ne_zero]

/-- The vertical integrals separate the rows once they have been sorted by
parity and by length. Nonzero row factors do not affect independence. -/
theorem sorted_independent {a : Fin m → ℕ} {b : Fin n → ℕ} {r c δ : ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hc : c < δ)
    (hr : δ + 2*(m+n-1) ≤ r)
    (he : ∀ i, Even (heights a b i) → c = 0)
    (ho : ∀ i, Odd (heights a b i) → r % 2 = δ % 2)
    (w : Index m n → ℂ) (hz : ∀ s : ℕ, s < m+n →
      ∑ i, w i * vertical (risingRows r (heights a b i)) c (δ+2*s)
        (-((heights a b i:ℝ)+1)/2) = 0) : ∀ i, w i = 0 := by
  let M := momentMatrix (fun i ↦ evenRow r δ (a i)) (fun i ↦ oddRow r δ c (b i))
    evenNode oddNode
  have hm : M.det ≠ 0 := appendix_moment_det_ne_zero ha hb hc hr
  let N := Complex.ofRealHom.mapMatrix M
  have hn : N.det ≠ 0 := by
    unfold N
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hm
  have heq (i j : Index m n) :
      vertical (risingRows r (heights a b i)) c (δ+2*(finSumFinEquiv j).val)
      (-((heights a b i:ℝ)+1)/2) = phase a b r δ c i * N i j := by
    cases i with
    | inl i =>
      have h0 := he (.inl i) ⟨a i,two_mul (a i)⟩
      rw [h0]
      exact vertical_even_center r (a i) δ _
    | inr i => exact vertical_odd_center r (b i) c δ _ (ho (.inr i) ⟨b i,rfl⟩)
  let u i := w i * phase a b r δ c i
  have hv : u ᵥ* N = 0 := by
    funext j
    change ∑ i, w i * phase a b r δ c i * N i j = 0
    simp_rw [mul_assoc, ← heq]
    exact hz _ (finSumFinEquiv j).isLt
  have hu := Matrix.eq_zero_of_vecMul_eq_zero hn hv
  intro i
  have hi : w i * phase a b r δ c i = 0 := congrFun hu i
  exact (mul_eq_zero.mp hi).resolve_right (phase_ne_zero a b r δ c i)

private theorem heights_injective {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) : Function.Injective (heights a b) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change 2*a i = 2*a j at h
      exact congrArg Sum.inl (ha.injective (by omega : a i = a j))
    | inr j =>
      change 2*a i = 2*b j+1 at h
      omega
  | inr i =>
    cases j with
    | inl j =>
      change 2*b i+1 = 2*a j at h
      omega
    | inr j =>
      change 2*b i+1 = 2*b j+1 at h
      exact congrArg Sum.inr (hb.injective (by omega : b i = b j))

end Rows

/-- Sort an arbitrary finite set of heights into increasing even and odd blocks. -/
theorem sorted_heights {ι : Type} [Fintype ι] {h : ι → ℕ} (hh : Function.Injective h) :
    ∃ (m n : ℕ) (a : Fin m → ℕ) (b : Fin n → ℕ) (e : Index m n ≃ ι),
      StrictMono a ∧ StrictMono b ∧ ∀ i, h (e i) = heights a b i := by
  classical
  let A := (univ.filter (fun i ↦ Even (h i))).image (fun i ↦ h i / 2)
  let B := (univ.filter (fun i ↦ Odd (h i))).image (fun i ↦ h i / 2)
  let m := A.card
  let n := B.card
  let a : Fin m → ℕ := A.orderEmbOfFin rfl
  let b : Fin n → ℕ := B.orderEmbOfFin rfl
  have ha : StrictMono a := (A.orderEmbOfFin rfl).strictMono
  have hb : StrictMono b := (B.orderEmbOfFin rfl).strictMono
  have hs (i : Index m n) : ∃ j, h j = heights a b i := by
    cases i with
    | inl i =>
      obtain ⟨j,hj,he⟩ := mem_image.mp (show a i ∈ A from A.orderEmbOfFin_mem rfl i)
      obtain ⟨k,hk⟩ := (mem_filter.mp hj).2
      change h j / 2 = a i at he
      exact ⟨j,show h j = 2*a i by omega⟩
    | inr i =>
      obtain ⟨j,hj,he⟩ := mem_image.mp (show b i ∈ B from B.orderEmbOfFin_mem rfl i)
      obtain ⟨k,hk⟩ := (mem_filter.mp hj).2
      change h j / 2 = b i at he
      exact ⟨j,show h j = 2*b i+1 by omega⟩
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro i j hij
    apply heights_injective ha hb
    rw [← hf,← hf,hij]
  have hsur : Function.Surjective f := by
    intro j
    rcases Nat.even_or_odd (h j) with he | ho
    · have hm : h j / 2 ∈ A := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,he⟩,rfl⟩
      have heq : Set.range a = ↑A := A.range_orderEmbOfFin rfl
      obtain ⟨i,hi⟩ := (show h j/2 ∈ Set.range a by rw [heq]; exact hm)
      refine ⟨.inl i,hh ?_⟩
      rw [hf]
      change 2 * a i = h j
      obtain ⟨k,hk⟩ := he
      omega
    · have hm : h j / 2 ∈ B := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,ho⟩,rfl⟩
      have heq : Set.range b = ↑B := B.range_orderEmbOfFin rfl
      obtain ⟨i,hi⟩ := (show h j/2 ∈ Set.range b by rw [heq]; exact hm)
      refine ⟨.inr i,hh ?_⟩
      rw [hf]
      change 2 * b i + 1 = h j
      obtain ⟨k,hk⟩ := ho
      omega
  exact ⟨m,n,a,b,Equiv.ofBijective f ⟨hinj,hsur⟩,ha,hb,hf⟩

/-- Separation of the centered rising rows by the first consecutive vertical
integrals in Proposition A.4. The lengths need only be distinct. -/
theorem centered_independent {ι : Type} [Fintype ι] {h : ι → ℕ} {r c δ : ℕ}
    (hh : Function.Injective h) (hc : c < δ) (hr : δ + 2*(Fintype.card ι - 1) ≤ r)
    (he : ∀ i, Even (h i) → c = 0) (ho : ∀ i, Odd (h i) → r % 2 = δ % 2)
    (w : ι → ℂ) (hz : ∀ s : ℕ, s < Fintype.card ι →
      ∑ i, w i * vertical (risingRows r (h i)) c (δ+2*s) (-((h i:ℝ)+1)/2) = 0) :
    ∀ i, w i = 0 := by
  obtain ⟨m,n,a,b,e,ha,hb,hx⟩ := sorted_heights hh
  have hcard : Fintype.card ι = m+n := by
    rw [← Fintype.card_congr e]
    simp [Index]
  have hu : ∀ i, w (e i) = 0 := by
    refine sorted_independent ha hb hc (by omega)
      (fun i hi ↦ he (e i) (by rwa [hx])) (fun i hi ↦ ho (e i) (by rwa [hx])) (w ∘ e) ?_
    intro s hs
    have ht := hz s (by omega)
    rw [← e.sum_comp] at ht
    simp_rw [hx] at ht
    exact ht
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hu j

end
end BinomialPowerSums.MixedMoments
