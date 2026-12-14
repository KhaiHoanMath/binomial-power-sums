import BinomialPowerSums.SymplecticTransvectionClosure
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial curves of transvection axes

If a polynomial vector curve has spanning coefficient vectors, then
its values avoid any fixed finite list of nonzero orthogonality
hyperplanes outside finitely many parameters. In particular, an
infinite set of available transvection axes on such a curve supplies
the three-hyperplane criterion and a full nonzero vector orbit.
-/

namespace BinomialPowerSums.SymplecticPolynomialAxes

open SymplecticTransvectionClosure
noncomputable section
variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]
  (B : LinearMap.BilinForm C V) (ha : B.IsAlt)
  (G : Subgroup (V ≃ₗ[C] V))

def curve {n : ℕ} (p : Fin n → V) (t : C) : V := ∑ i, t^i.val • p i

private def pairingPolynomial {n : ℕ} (p : Fin n → V) (x : V) : Polynomial C :=
  ∑ i, Polynomial.monomial i.val (B (p i) x)

private theorem pairingPolynomial_coeff {n : ℕ} (p : Fin n → V) (x : V) (i : Fin n) :
    (pairingPolynomial B p x).coeff i.val = B (p i) x := by
  classical
  rw [pairingPolynomial,Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [Polynomial.coeff_monomial,hne]
  · simp

private theorem pairingPolynomial_eval {n : ℕ} (p : Fin n → V) (x : V) (t : C) :
    (pairingPolynomial B p x).eval t = B (curve p t) x := by
  simp only [pairingPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
    curve,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem pairingPolynomial_ne_zero (hn : B.Nondegenerate)
    {n : ℕ} (p : Fin n → V) (hspan : Submodule.span C (Set.range p) = ⊤)
    (x : V) (hx : x ≠ 0) : pairingPolynomial B p x ≠ 0 := by
  intro hz
  have hc (i : Fin n) : B (p i) x = 0 := by
    rw [← pairingPolynomial_coeff,hz,Polynomial.coeff_zero]
  have hle : Submodule.span C (Set.range p) ≤ LinearMap.ker (B.flip x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hc i
  rw [hspan] at hle
  apply hx
  exact hn.2 x (fun v => hle Submodule.mem_top)

/-- An infinite set of axes on a spanning polynomial curve avoids
three prescribed nonzero orthogonality hyperplanes simultaneously. -/
theorem avoidance_of_polynomial_axes (hn : B.Nondegenerate)
    {n : ℕ} (p : Fin n → V) (hspan : Submodule.span C (Set.range p) = ⊤)
    (S : Set C) (hS : S.Infinite) (haxis : ∀ t ∈ S, Axis B ha G (curve p t)) :
    AvoidsThreeHyperplanes B ha G := by
  intro x y z hx hy hz
  let P := pairingPolynomial B p x * pairingPolynomial B p y * pairingPolynomial B p z
  have hP : P ≠ 0 := mul_ne_zero
    (mul_ne_zero (pairingPolynomial_ne_zero B hn p hspan x hx)
      (pairingPolynomial_ne_zero B hn p hspan y hy))
    (pairingPolynomial_ne_zero B hn p hspan z hz)
  have hex : ∃ t ∈ S, P.eval t ≠ 0 := by
    by_contra! h
    apply hP
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact hS.mono fun t ht => h t ht
  obtain ⟨t,ht,hPt⟩ := hex
  have he : P.eval t = B (curve p t) x * B (curve p t) y * B (curve p t) z := by
    simp only [P,Polynomial.eval_mul,pairingPolynomial_eval]
  rw [he] at hPt
  have hxy := (mul_ne_zero_iff.mp hPt).1
  exact ⟨curve p t,haxis t ht,(mul_ne_zero_iff.mp hxy).1,
    (mul_ne_zero_iff.mp hxy).2,(mul_ne_zero_iff.mp hPt).2⟩

/-- A spanning polynomial curve of full transvection axes is sufficient
for transitivity on every nonzero vector, using only field and linear algebra. -/
theorem transitive_of_polynomial_axes [FiniteDimensional C V] (hn : B.Nondegenerate)
    {n : ℕ} (p : Fin n → V) (hspan : Submodule.span C (Set.range p) = ⊤)
    (S : Set C) (hS : S.Infinite) (haxis : ∀ t ∈ S, Axis B ha G (curve p t))
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : V ≃ₗ[C] V, e ∈ G ∧ e x = y :=
  transitive_of_avoidance B ha G hn
    (avoidance_of_polynomial_axes B ha G hn p hspan S hS haxis) x y hx hy

end
end BinomialPowerSums.SymplecticPolynomialAxes
