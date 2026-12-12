import BinomialPowerSums.CofactorDivisibilityParameters
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-! # Divisibility of a minor at a negative row

A determinant argument for Theorem A.3. Suppose a free module surjects
onto a sum of cyclic modules of lengths `ℓ i`. All but `p` columns of a
square matrix `A` map to zero, and the exceptional columns are multiples
of `u ^ r`. We prove divisibility of the determinant directly over a
commutative ring. This avoids choosing Smith coordinates.

Lift the surjection and preimages of the standard generators to matrices
`B` and `C`, so `B * C` reduces to the identity modulo `u`. The block
matrix with rows `[A, C]` and `[-B * A, 0]` has determinant
`det A * det (B * C)`. Cap every length at a threshold `t`. A Leibniz
term loses at most `p * t` of the capped sum and gains `p * r`. The
threshold at the first retained chain yields the two cofactor bounds.
-/

namespace BinomialPowerSums.Cofactor

open Finset Matrix

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- A term in the determinant can skip at most one row bound for each
exceptional column. The bound for each skipped row is at most `t`. -/
theorem pow_dvd_det_of_rows (u : R) (A : Matrix ι ι R) (S : Finset ι)
    (w : ι → ℕ) (r t : ℕ) (hw : ∀ i, w i ≤ t)
    (hs : ∀ j ∈ S, ∀ i, u ^ r ∣ A i j)
    (ho : ∀ j ∉ S, ∀ i, u ^ w i ∣ A i j) :
    u ^ (r * S.card + ∑ i, w i - t * S.card) ∣ A.det := by
  rw [det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let e (j : ι) := if j ∈ S then r else w (σ j)
  have hsum : r * S.card + ∑ i, w i ≤ ∑ j, e j + t * S.card := by
    have h := sum_le_sum (s := univ) (fun j _ ↦
      show (if j ∈ S then r else 0) + w (σ j) ≤ e j + (if j ∈ S then t else 0) by
        by_cases hj : j ∈ S
        · simpa [e, hj] using hw (σ j)
        · simp [e, hj])
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_mem S (fun _ ↦ r),
      Fintype.sum_ite_mem S (fun _ ↦ t), Equiv.sum_comp σ w] at h
    simpa only [sum_const, smul_eq_mul, Nat.mul_comm S.card] using h
  refine (pow_dvd_pow u (Nat.sub_le_iff_le_add.mpr hsum)).trans ?_
  rw [← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro j _
  dsimp only [e]
  split
  · exact hs j ‹_› _
  · exact ho j ‹_› _

/-- The auxiliary determinant evaluates without any assumption on the
invertibility of `A`. -/
theorem det_auxiliary (A : Matrix ι ι R) (B : Matrix κ ι R) (C : Matrix ι κ R) :
    (fromBlocks A C (-(B * A)) 0).det = A.det * (B * C).det := by
  have h :
      fromBlocks (1 : Matrix ι ι R) 0 B (1 : Matrix κ κ R) *
        fromBlocks A C (-(B * A)) 0 = fromBlocks A C 0 (B * C) := by
    rw [fromBlocks_multiply]
    simp
  have hd := congrArg Matrix.det h
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, one_mul] using hd

/-- Reduction of the product of the two lifts modulo `u` allows its
determinant to be cancelled from any divisibility by a power of `u`. -/
theorem isCoprime_det_of_reduction (u : R) (D : Matrix κ κ R)
    (h : ∀ i j, u ∣ D i j - (1 : Matrix κ κ R) i j) : IsCoprime u D.det := by
  let f := Ideal.Quotient.mk (Ideal.span ({u} : Set R))
  have hf : f.mapMatrix D = f.mapMatrix (1 : Matrix κ κ R) := by
    ext i j
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i j))
  have he : f D.det = f 1 := by
    rw [f.map_det, hf, map_one, det_one, map_one]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  refine ⟨-c, 1, ?_⟩
  rw [neg_mul, one_mul, mul_comm c, ← hc, neg_sub, sub_add_cancel]

/-- Rectangular row constraints suffice. The auxiliary columns are not
exceptional because their bottom entries vanish. -/
theorem pow_dvd_det_of_lifts (u : R) (A : Matrix ι ι R) (S : Finset ι)
    (B : Matrix κ ι R) (C : Matrix ι κ R) (w : κ → ℕ) (r t : ℕ)
    (hw : ∀ i, w i ≤ t)
    (hl : ∀ i j, u ∣ (B * C) i j - (1 : Matrix κ κ R) i j)
    (hs : ∀ j ∈ S, ∀ i, u ^ r ∣ A i j)
    (ho : ∀ j ∉ S, ∀ i, u ^ w i ∣ (B * A) i j) :
    u ^ (r * S.card + ∑ i, w i - t * S.card) ∣ A.det := by
  let v : ι ⊕ κ → ℕ := Sum.elim (fun _ ↦ 0) w
  let T := S.image (Sum.inl : ι → ι ⊕ κ)
  have hc : T.card = S.card := card_image_of_injective S Sum.inl_injective
  have hv : ∑ i, v i = ∑ i, w i := by simp [Fintype.sum_sum_type, v]
  apply (isCoprime_det_of_reduction u _ hl).pow_left.dvd_of_dvd_mul_right
  rw [← det_auxiliary, ← hc, ← hv]
  apply pow_dvd_det_of_rows
  · rintro (i | i)
    · exact Nat.zero_le _
    · exact hw i
  · intro j hj
    obtain ⟨j, hS, rfl⟩ := mem_image.mp hj
    rintro (i | i)
    · exact hs j hS i
    · rw [fromBlocks_apply₂₁, Matrix.neg_apply, dvd_neg, Matrix.mul_apply]
      exact dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hs j hS k) _
  · intro j hj
    rintro (i | i)
    · simp [v]
    · cases j with
      | inl j =>
        rw [fromBlocks_apply₂₁, Matrix.neg_apply, dvd_neg]
        exact ho j (fun h ↦ hj (mem_image_of_mem _ h)) i
      | inr j => simp

/-- The cyclic modules in the local evaluation. -/
abbrev CyclicRows (u : R) (ℓ : κ → ℕ) :=
  (i : κ) → R ⧸ Ideal.span ({u ^ ℓ i} : Set R)

omit [Fintype κ] [DecidableEq κ] in
/-- Lift the component functionals of the surjection coefficient by
coefficient. No compatibility between the choices of representatives
is needed. -/
theorem lift_functionals (u : R) (ℓ : κ → ℕ)
    (Φ : (ι → R) →ₗ[R] CyclicRows u ℓ) :
    ∃ B : Matrix κ ι R, ∀ (x : ι → R) i,
      Ideal.Quotient.mk (Ideal.span ({u ^ ℓ i} : Set R)) (∑ j, B i j * x j) = Φ x i := by
  choose b hb using fun (i : κ) (j : ι) ↦
    Ideal.Quotient.mk_surjective (Φ (Pi.single j 1) i)
  refine ⟨Matrix.of b, ?_⟩
  intro x i
  have hx : (∑ j, x j • Pi.single j (1 : R)) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hx, map_sum, Finset.sum_apply]
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.of_apply, mul_comm, map_smul, Pi.smul_apply, ← hb i j]
  rfl

/-- Divisibility for a free module mapping onto cyclic quotients. The
surjection need not have been diagonalized. In the application `u=n+j`
and the source is the module of reflection-invariant polynomials. -/
theorem pow_dvd_det_of_surjection (u : R) (A : Matrix ι ι R) (S : Finset ι)
    (ℓ : κ → ℕ) (r t : ℕ) (hℓ : ∀ i, 0 < ℓ i)
    (Φ : (ι → R) →ₗ[R] CyclicRows u ℓ) (hΦ : Function.Surjective Φ)
    (hs : ∀ j ∈ S, ∀ i, u ^ r ∣ A i j)
    (ho : ∀ j ∉ S, Φ (fun i ↦ A i j) = 0) :
    u ^ (r * S.card + ∑ i, min (ℓ i) t - t * S.card) ∣ A.det := by
  obtain ⟨B, hB⟩ := lift_functionals u ℓ Φ
  choose c hc using fun (j : κ) ↦ hΦ (fun i ↦
    Ideal.Quotient.mk (Ideal.span ({u ^ ℓ i} : Set R)) ((1 : Matrix κ κ R) i j))
  let C : Matrix ι κ R := Matrix.of (fun i j ↦ c j i)
  apply pow_dvd_det_of_lifts u A S B C (fun i ↦ min (ℓ i) t) r t
    (fun i ↦ min_le_right _ _) _ hs
  · intro j hj i
    refine (pow_dvd_pow u (min_le_left (ℓ i) t)).trans ?_
    rw [← Ideal.Quotient.eq_zero_iff_dvd, Matrix.mul_apply]
    exact (hB (fun k ↦ A k j) i).trans (congrFun (ho j hj) i)
  · intro i j
    refine (dvd_pow_self u (hℓ i).ne').trans ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Matrix.mul_apply]
    exact (hB (c j) i).trans (congrFun (hc j) i)

end BinomialPowerSums.Cofactor

/-! # Jordan lengths and cofactor orders at a negative row

For both choices of row step the lengths are an arithmetic progression
with difference `-4`. Cap them at the length of the chain with index
`2 * M / q`, where `M = L - j`. The resulting determinant estimate
accounts simultaneously for the two possible positions of a deleted
column and for the common factor.
-/

namespace BinomialPowerSums.Cofactor

open Finset Matrix

/-- For the ordinary family this is zero. For the alternating family
this is the parity of `M`. -/
def parity (q M : ℕ) : ℕ := 2 * M / q % 2

/-- Number of Jordan chains of the indicated parity in the tensor square. -/
def chainCount (r q M : ℕ) : ℕ := (r + 1 - parity q M) / 2

/-- Length of the chain at index `parity q M + 2 * i`. -/
def lengthAt (r q M i : ℕ) : ℕ := 2 * r - 1 - 2 * (parity q M + 2 * i)

/-- The lengths of all cyclic summands of the parity eigenspace. -/
def lengths (r q M : ℕ) (i : Fin (chainCount r q M)) : ℕ := lengthAt r q M i.val

/-- The length `r + d_j`, because `q` divides two. -/
def cutoff (r q M : ℕ) : ℕ := 2 * r - 1 - 2 * (2 * M / q)

/-- Exponent to be removed from all the cofactors at this row. -/
def commonOrder (r q M : ℕ) : ℕ := baseline r q M - (cutoff r q M - r)

/-- Required remaining exponent. The boolean test refers to the omitted
column, whose row shift is `q * a`. -/
def residualOrder (r q M a j : ℕ) : ℕ :=
  if q * a < j then r - cutoff r q M else cutoff r q M - r

theorem lengths_pos (r q M : ℕ) (i : Fin (chainCount r q M)) :
    0 < lengths r q M i := by
  have hi := i.isLt
  unfold chainCount at hi
  unfold lengths lengthAt
  omega

theorem cutoff_le_baseline {r q M : ℕ} (h : 2 * M / q < r) :
    cutoff r q M ≤ baseline r q M := by
  unfold baseline cutoff
  apply le_add_left
  have h0 : 0 ∈ range ((r + 1 - 2 * M / q) / 2) := mem_range.mpr (by omega)
  simpa using single_le_sum (f := fun i ↦ 2 * r - 1 - 2 * (2 * M / q + 2 * i))
    (fun _ _ ↦ Nat.zero_le _) h0

/-- The cap replaces the first `M/q` lengths by copies of the threshold
and leaves the other summands unchanged. -/
theorem capped_sum {r q M : ℕ} (hq : q = 1 ∨ q = 2) (h : 2 * M / q < r) :
    r * (M / q) + ∑ i, min (lengths r q M i) (cutoff r q M) =
      baseline r q M + cutoff r q M * (M / q) := by
  have hfirst : parity q M + 2 * (M / q) = 2 * M / q := by
    unfold parity
    rcases hq with rfl | rfl <;> omega
  have hcount : chainCount r q M = M / q + (r + 1 - 2 * M / q) / 2 := by
    unfold chainCount
    omega
  let f := fun i ↦ min (lengthAt r q M i) (cutoff r q M)
  rw [show (∑ i, min (lengths r q M i) (cutoff r q M)) =
      ∑ i ∈ range (chainCount r q M), f i from Fin.sum_univ_eq_sum_range f _,
    hcount, sum_range_add]
  have hhead : ∑ i ∈ range (M / q), f i = cutoff r q M * (M / q) := by
    calc
      _ = ∑ _i ∈ range (M / q), cutoff r q M := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        dsimp only [f, lengthAt, cutoff]
        exact min_eq_right (by omega)
      _ = _ := by rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm]
  have htail (i : ℕ) : f (M / q + i) = 2 * r - 1 - 2 * (2 * M / q + 2 * i) := by
    dsimp only [f, lengthAt, cutoff]
    omega
  simp_rw [hhead, htail]
  unfold baseline
  omega

/-- Both local alternatives as a single natural-number formula, including
the exact common factor to remove. -/
theorem capped_exponent {r q M a j p : ℕ}
    (hq : q = 1 ∨ q = 2) (h : 2 * M / q < r)
    (hp : p = M / q + if q * a < j then 1 else 0) :
    r * p + ∑ i, min (lengths r q M i) (cutoff r q M) - cutoff r q M * p =
      commonOrder r q M + residualOrder r q M a j := by
  have hh := cutoff_le_baseline h
  have hs := capped_sum hq h
  unfold commonOrder residualOrder
  rw [hp]
  split <;> simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero] <;> omega

/-- The first `m+1` columns are the selected shifts. Column `a` is
deleted and the other columns retain their order. -/
def exceptional {n : ℕ} (m q j : ℕ) (a : Fin (n + 1)) : Finset (Fin n) :=
  univ.filter fun b ↦ (a.succAbove b).val ≤ m ∧ j ≤ q * (a.succAbove b).val

theorem exceptional_card {n m q j : ℕ} (a : Fin (n + 1))
    (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hj : 1 ≤ j) (hL : j ≤ q * m) :
    (exceptional m q j a).card = (q * m - j) / q + if q * a.val < j then 1 else 0 := by
  let p := (q * m - j) / q + if q * a.val < j then 1 else 0
  have hp : p ≤ m := by
    unfold p
    rcases hq with rfl | rfl <;> split <;> omega
  have hbiff (b : Fin n) : b ∈ exceptional m q j a ↔ m - p ≤ b.val ∧ b.val < m := by
    rw [exceptional, mem_filter, and_iff_right (mem_univ b)]
    have hv : (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
      by_cases h : b.val < a.val <;> simp [Fin.succAbove, Fin.lt_def, h]
    rw [hv]
    unfold p
    rcases hq with rfl | rfl <;> split_ifs <;> omega
  have him : (exceptional m q j a).image Fin.val = Ico (m - p) m := by
    ext k
    rw [mem_image, mem_Ico]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (hbiff b).mp hb
    · intro hk
      exact ⟨⟨k, by omega⟩, (hbiff _).mpr hk, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico, Nat.sub_sub_self hp]

/-- The local divisibility of every selected maximal minor for both row
steps. The last columns and the low shifts lie in the kernel of the local
evaluation. High shifts are multiples of `u ^ r` before evaluation. -/
theorem cofactor_dvd {R : Type*} [CommRing R] {n r m q j : ℕ}
    (u : R) (A : Matrix (Fin n) (Fin (n + 1)) R) (a : Fin (n + 1))
    (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r + 1) / 2 else r / 2)
    (hj : 1 ≤ j) (hL : j ≤ q * m)
    (Φ : (Fin n → R) →ₗ[R] CyclicRows u (lengths r q (q * m - j)))
    (hΦ : Function.Surjective Φ)
    (hs : ∀ b : Fin (n + 1), b.val ≤ m → j ≤ q * b.val → ∀ i, u ^ r ∣ A i b)
    (ho : ∀ b : Fin (n + 1), m < b.val ∨ q * b.val < j → Φ (fun i ↦ A i b) = 0) :
    u ^ (commonOrder r q (q * m - j) + residualOrder r q (q * m - j) a.val j) ∣
      (A.submatrix id a.succAbove).det := by
  have h : 2 * (q * m - j) / q < r := by
    rcases hq with rfl | rfl <;> norm_num at hm <;> omega
  rw [← capped_exponent hq h (exceptional_card a hn ha hq hj hL)]
  apply pow_dvd_det_of_surjection u _ _ _ _ _ (lengths_pos _ _ _) Φ hΦ
  · intro b hb i
    obtain ⟨_, hl, hh⟩ := mem_filter.mp hb
    exact hs _ hl hh i
  · intro b hb
    simp only [exceptional, mem_filter, mem_univ, true_and] at hb
    exact ho _ (by omega)

end BinomialPowerSums.Cofactor
