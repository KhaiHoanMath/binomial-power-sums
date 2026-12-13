import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Algebraic independence from a constant-vector orbit

A polynomial relation over the base field is preserved by its field
automorphisms. If the orbit of a finite tuple contains every nonzero
constant vector after a surjective linear change of coordinates, the
relation vanishes on a box with infinite sides and is zero. The constants
may lie in any infinite subfield of the ambient field.
-/

namespace BinomialPowerSums.PolynomialOrbit

open MvPolynomial
noncomputable section

variable {C K L ι : Type*} [Field C] [Infinite C] [Field K] [Field L]
  [Algebra C L] [Algebra K L] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The coordinate polynomials of a linear map. -/
def linearForms (T : (ι → L) →ₗ[L] (ι → L)) (i : ι) : MvPolynomial ι L :=
  ∑ j, MvPolynomial.C (T (Pi.single j 1) i) * X j

omit [Nonempty ι] in
theorem eval_linearForms (T : (ι → L) →ₗ[L] (ι → L)) (x : ι → L) (i : ι) :
    eval x (linearForms T i) = T x i := by
  classical
  calc
    eval x (linearForms T i) = ∑ j, T (Pi.single j 1) i * x j := by
      simp [linearForms]
    _ = ∑ j, T (Pi.single j (x j)) i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show Pi.single j (x j) = x j • Pi.single j (1 : L) by
        funext k
        rcases eq_or_ne k j with rfl | h
        · simp
        · simp [h]]
      simp [map_smul, mul_comm]
    _ = T (∑ j, Pi.single j (x j)) i := by simp
    _ = T x i := by rw [Finset.univ_sum_single]

omit [Fintype ι] [DecidableEq ι] in
/-- Constant points with every coordinate nonzero already detect every
polynomial over an arbitrary field extension of the infinite constant field. -/
theorem eq_zero_of_constant_nonzero_values (p : MvPolynomial ι L)
    (hp : ∀ c : ι → C, c ≠ 0 → eval (fun i => algebraMap C L (c i)) p = 0) :
    p = 0 := by
  classical
  let s : Set L := (algebraMap C L) '' ({0}ᶜ : Set C)
  have hs : s.Infinite :=
    (Set.finite_singleton (0 : C)).infinite_compl.image
      (algebraMap C L).injective.injOn
  apply MvPolynomial.funext_set (fun _ : ι => s) (fun _ => hs)
  intro x hx
  have hm (i : ι) : ∃ c : C, c ≠ 0 ∧ algebraMap C L c = x i := by
    rcases hx i (Set.mem_univ i) with ⟨c,hc,he⟩
    exact ⟨c,hc,he⟩
  choose c hc he using hm
  have hcn : c ≠ 0 := by
    intro hz
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hc i (congrFun hz i)
  have h := hp c hcn
  simpa only [he, map_zero] using h

/-- A full nonzero constant-vector orbit under base-field automorphisms
forces algebraic independence of the original tuple. -/
theorem independent_of_constant_orbit (T : (ι → L) →ₗ[L] (ι → L))
    (hT : Function.Surjective T) (u : ι → L)
    (horbit : ∀ c : ι → C, c ≠ 0 → ∃ σ : L ≃ₐ[K] L,
      (fun i => σ (u i)) = T (fun i => algebraMap C L (c i))) :
    AlgebraicIndependent K u := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hp
  let q : MvPolynomial ι L :=
    eval₂Hom (MvPolynomial.C.comp (algebraMap K L)) (linearForms T) p
  have hqeval (x : ι → L) : eval x q = aeval (T x) p := by
    change eval x (eval₂ (MvPolynomial.C.comp (algebraMap K L)) (linearForms T) p) = _
    rw [eval_eval₂]
    have hc : (eval x).comp (MvPolynomial.C.comp (algebraMap K L)) = algebraMap K L := by
      ext a
      simp
    rw [hc]
    simp only [eval_linearForms, aeval_def]
  have hq : q = 0 := eq_zero_of_constant_nonzero_values (C := C) q (by
    intro c hc
    obtain ⟨σ,hσ⟩ := horbit c hc
    rw [hqeval, ← hσ]
    have hh := MvPolynomial.comp_aeval_apply (f := u) σ.toAlgHom p
    rw [hp,map_zero] at hh
    exact hh.symm)
  have hzero (x : ι → L) : aeval x p = 0 := by
    obtain ⟨y,rfl⟩ := hT x
    rw [← hqeval,hq,map_zero]
  apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [map_zero]
  let : Infinite L := Infinite.of_injective (algebraMap C L) (algebraMap C L).injective
  apply MvPolynomial.funext
  intro x
  simpa only [eval_map, aeval_def, map_zero] using hzero x

end
end BinomialPowerSums.PolynomialOrbit
