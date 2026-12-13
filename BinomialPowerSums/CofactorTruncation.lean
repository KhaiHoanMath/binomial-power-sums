import BinomialPowerSums.CofactorChainMap

/-! # The polynomial-module structure at a negative row

Use `R = ℚ[x,y]/(x^r,y^r)` with the variable `X` of the coefficient
ring acting as `x+y-(L-M)`. Under this action `rowFactor L M` acts as
`x+y`. A rational linear map intertwining this operator with multiplication
by the row factor automatically respects every coefficient polynomial.
The cyclic quotient maps can therefore be transported from the tensor
space to the algebra used by the local evaluation.
-/

namespace BinomialPowerSums.Cofactor

open Polynomial TensorChains
noncomputable section

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generators `x,y` over ℚ reduce to the generator `x` over the
row ring once the image of the row factor is `x+y`. -/
theorem generated_over_row [Algebra ℚ[X] R] (x y : R) (u : ℚ[X])
    (hgen : Algebra.adjoin ℚ ({x, y} : Set R) = ⊤)
    (hC : ∀ a : ℚ, algebraMap ℚ[X] R (C a) = algebraMap ℚ R a)
    (hu : algebraMap ℚ[X] R u = x+y) :
    Function.Surjective (aeval (R := ℚ[X]) x) := by
  intro z
  have hz : z ∈ Algebra.adjoin ℚ ({x, y} : Set R) := by
    rw [hgen]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨X, aeval_X _⟩
    · exact ⟨C u - X, by rw [map_sub, aeval_C, hu, aeval_X, add_sub_cancel_left]⟩
  | algebraMap a =>
    exact ⟨C (C a), by rw [aeval_C, hC]⟩
  | add z w _ _ hz hw =>
    obtain ⟨P, rfl⟩ := hz
    obtain ⟨Q, rfl⟩ := hw
    exact ⟨P + Q, map_add _ _ _⟩
  | mul z w _ _ hz hw =>
    obtain ⟨P, rfl⟩ := hz
    obtain ⟨Q, rfl⟩ := hw
    exact ⟨P * Q, map_mul _ _ _⟩

/-- Commuting with the translated generator implies polynomial linearity. -/
theorem linear_over_row [Algebra ℚ[X] R] {V : Type*} [AddCommGroup V]
    [Module ℚ V] [Module ℚ[X] V] [IsScalarTower ℚ ℚ[X] V]
    (L M : ℕ) (F : R →ₗ[ℚ] V)
    (hC : ∀ a : ℚ, algebraMap ℚ[X] R (C a) = algebraMap ℚ R a)
    (hu : ∀ z, F (algebraMap ℚ[X] R (rowFactor L M) * z) = rowFactor L M • F z)
    (p : ℚ[X]) (z : R) : F (p • z) = p • F z := by
  have hc (a : ℚ) (w : R) : F (algebraMap ℚ[X] R (C a) * w) = C a • F w := by
    rw [hC, ← Algebra.smul_def, map_smul]
    exact (IsScalarTower.algebraMap_smul ℚ[X] a (F w)).symm
  have hx (w : R) : F (algebraMap ℚ[X] R X * w) = (X : ℚ[X]) • F w := by
    have h : (X : ℚ[X]) = rowFactor L M + C (-(↑(L-M : ℕ) : ℚ)) := by
      rw [rowFactor, sub_add_cancel]
    rw [h, map_add, add_mul, map_add, hu, hc, add_smul]
  rw [Algebra.smul_def]
  induction p using Polynomial.induction_on generalizing z with
  | C a => exact hc _ _
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (algebraMap ℚ[X] R), mul_assoc, ih, hx, ← mul_smul]

/-- Transport a single tensor-space projection to the local algebra.
The ring structure on `R` stays fixed while the polynomial action varies
with the negative row. -/
theorem local_presentation_of_chainMap {r q L M : ℕ} (ε : ℚ[X])
    (hε : ε = if q = 1 then 1 else -1)
    (x y : R) (σ : R →ₐ[ℚ] R) (e : R ≃ₗ[ℚ] Space ℚ r)
    (hgen : Algebra.adjoin ℚ ({x, y} : Set R) = ⊤)
    (hsx : σ x = y) (hsy : σ y = x)
    (hl : ∀ z, e ((x+y)*z) = lower ℚ r (e z))
    (hs : ∀ z, e (σ z) = swap ℚ r (e z))
    (T : Space ℚ r →ₗ[ℚ] CyclicRows (rowFactor L M) (lengths r q M))
    (hlower : ∀ v, T (lower ℚ r v) = rowFactor L M • T v)
    (honto : ∀ z, ∃ v, swap ℚ r v = ((if q = 1 then (1:ℚ) else -1)^M) • v ∧ T v = z) :
    ∃ (_A : Algebra ℚ[X] R) (τ : R →ₐ[ℚ[X]] R)
        (U : R →ₗ[ℚ[X]] CyclicRows (rowFactor L M) (lengths r q M)),
      algebraMap ℚ[X] R (rowFactor L M) = x + y ∧
      Function.Surjective (aeval (R := ℚ[X]) x) ∧ τ x = y ∧ τ y = x ∧
      ∀ z, ∃ w, τ w = algebraMap ℚ[X] R ε ^ M * w ∧ U w = z := by
  let t : R := x + y - (↑(L-M : ℕ) : R)
  let A := (aeval (R := ℚ) t).toRingHom.toAlgebra
  have heval (p : ℚ[X]) : algebraMap ℚ[X] R p = aeval t p := rfl
  have hC (a : ℚ) : algebraMap ℚ[X] R (C a) = algebraMap ℚ R a := by
    rw [heval, aeval_C]
  have hu : algebraMap ℚ[X] R (rowFactor L M) = x+y := by
    rw [rowFactor, heval, map_sub, aeval_X, aeval_C, map_neg, map_natCast, sub_neg_eq_add]
    exact sub_add_cancel _ _
  have ht : σ t = t := by
    unfold t
    rw [map_sub, map_add, hsx, hsy, map_natCast, add_comm y x]
  let τ : R →ₐ[ℚ[X]] R :=
    { σ.toRingHom with
      commutes' := by
        intro p
        change σ (algebraMap ℚ[X] R p) = algebraMap ℚ[X] R p
        rw [heval, ← aeval_algHom_apply, ht] }
  let F := T.comp e.toLinearMap
  have hF (w : R) : F (algebraMap ℚ[X] R (rowFactor L M) * w) = rowFactor L M • F w := by
    change T (e (algebraMap ℚ[X] R (rowFactor L M) * w)) = rowFactor L M • T (e w)
    rw [hu, hl, hlower]
  let U : R →ₗ[ℚ[X]] CyclicRows (rowFactor L M) (lengths r q M) :=
    { F.toAddHom with
      map_smul' := linear_over_row L M F hC hF }
  refine ⟨A, τ, U, hu, generated_over_row x y _ hgen hC hu, hsx, hsy, ?_⟩
  intro z
  obtain ⟨v, hv, hz⟩ := honto z
  refine ⟨e.symm v, ?_, ?_⟩
  · have hε' : ε = C (if q = 1 then (1:ℚ) else -1) := by
      rw [hε]
      split <;> simp
    change σ (e.symm v) = algebraMap ℚ[X] R ε ^ M * e.symm v
    rw [hε', hC, ← map_pow, ← Algebra.smul_def]
    apply e.injective
    rw [hs, map_smul, e.apply_symm_apply, hv]
  · change T (e (e.symm v)) = z
    rw [e.apply_symm_apply, hz]

/-- Assemble the local presentations for all negative rows. -/
theorem truncated_minor_estimate {r q m n : ℕ}
    (c d ε : ℚ[X]) (a : Fin (n + 1))
    (hr : 0 < r) (hn : m ≤ n) (ha : a.val ≤ m) (hq : q = 1 ∨ q = 2)
    (hm : m = if q = 1 then (r + 1) / 2 else r / 2)
    (hN : n = r*(q*m)/2 + 1)
    (hc : 2*c = X + ((q*m : ℕ) : ℚ[X])) (hd : 2*d = 1) (hε : ε = if q = 1 then 1 else -1)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (x y : R) (σ : R →ₐ[ℚ] R) (e : R ≃ₗ[ℚ] Space ℚ r)
    (hx : x ^ r = 0) (hy : y ^ r = 0)
    (hgen : Algebra.adjoin ℚ ({x, y} : Set R) = ⊤)
    (hsx : σ x = y) (hsy : σ y = x)
    (hl : ∀ z, e ((x+y)*z) = lower ℚ r (e z))
    (hs : ∀ z, e (σ z) = swap ℚ r (e z)) :
    let P := ((centeredMatrix r q m n c d ε).submatrix id a.succAbove).det
    ∃ Q : ℚ[X], P = factorProduct (q*m) (commonOrder r q) * Q ∧
      factorProduct (q*m) (fun M ↦ residualOrder r q M a.val (q*m-M)) ∣ Q ∧
      (P ≠ 0 → (Q.natDegree : ℤ) ≤ degreeAfterCancellation r q m) := by
  choose T hT using fun M ↦ exists_chainMap r q M (q*m) hq
  choose A τ U h using fun M ↦
    local_presentation_of_chainMap ε hε x y σ e hgen hsx hsy hl hs (T M) (hT M).1 (hT M).2
  exact @centered_minor_estimate r q m n c d ε a hr hn ha hq hm hN hc hd hε
    (fun _ ↦ R) (fun _ ↦ inferInstance) A (fun _ ↦ x) (fun _ ↦ y) τ U
    (fun M _ ↦ (h M).1) (fun _ _ ↦ hx) (fun _ _ ↦ hy) (fun M _ ↦ (h M).2.1)
    (fun M _ ↦ (h M).2.2.1) (fun M _ ↦ (h M).2.2.2.1) (fun M _ ↦ (h M).2.2.2.2)

end
end BinomialPowerSums.Cofactor
