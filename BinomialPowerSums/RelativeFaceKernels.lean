import BinomialPowerSums.RelativeFaceComplex
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.Ideal

/-! # Simultaneous vanishing along localized coordinate faces -/

open Polynomial
namespace BinomialPowerSums.RelativeFaces
noncomputable section
universe u
variable (R : Type u) [CommRing R]

def axis (n : ℕ) (i : Fin n) : row R n 0 :=
  ambientEquiv R n (MvPolynomial.X i * (MvPolynomial.X i - 1))

private theorem axis_zero (n : ℕ) : axis R (n+1) 0 = (X * (X-1) : (row R n 0)[X]) := by
  change (Polynomial.map _ ((MvPolynomial.finSuccEquiv R n) (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)))) = _
  simp [MvPolynomial.finSuccEquiv_X_zero]

private theorem axis_succ (n : ℕ) (i : Fin n) : axis R (n+1) i.succ = Polynomial.C (axis R n i) := by
  change (Polynomial.map _ ((MvPolynomial.finSuccEquiv R n) (MvPolynomial.X i.succ * (MvPolynomial.X i.succ - 1)))) = _
  simp [axis,MvPolynomial.finSuccEquiv_X_succ]

private theorem endpoints_iff_factor {A : Type*} [CommRing A] (p : A[X]) :
    p.eval 0 = 0 ∧ p.eval 1 = 0 ↔ X*(X-1) ∣ p := by
  constructor
  · rintro ⟨h₀,h₁⟩
    have hx : X ∣ p := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
    obtain ⟨q,hq⟩ := hx
    have hq₁ : q.eval 1 = 0 := by simpa [hq] using h₁
    have hq' : X-1 ∣ q := by simpa using (dvd_iff_isRoot.mpr hq₁ : X-C 1 ∣ q)
    obtain ⟨u,hu⟩ := hq'
    exact ⟨u, by rw [hq,hu,mul_assoc]⟩
  · rintro ⟨a,rfl⟩
    simp

private theorem vanishes_all (n : ℕ) (p : row R n 0) : vanishes R n p ↔ ∀ i, axis R n i ∣ p := by
  induction n with
  | zero => simp [vanishes]
  | succ n ih =>
    rw [Fin.forall_fin_succ, axis_zero, ← endpoints_iff_factor]
    change ((∀ k, vanishes R n (p.coeff k)) ∧ p.eval 0 = 0 ∧ p.eval 1 = 0) ↔ _
    simp only [axis_succ,C_dvd_iff_dvd_coeff,ih]
    constructor
    · rintro ⟨h,h0,h1⟩
      exact ⟨⟨h0,h1⟩,fun i k => h k i⟩
    · rintro ⟨⟨h0,h1⟩,h⟩
      exact ⟨fun k i => h i k,h0,h1⟩

private theorem boundary_inf (n : ℕ) :
    Ideal.span {boundary R n} = Finset.univ.inf (fun i : Fin n => Ideal.span {axis R n i}) := by
  ext p
  rw [Finset.inf_univ_eq_iInf,Ideal.mem_iInf,Ideal.mem_span_singleton,← kernel_eq_boundary,
    kernel_zero, vanishes_all]
  simp only [Ideal.mem_span_singleton]

/-- The ideal of the union is the intersection of the ideals of the
coordinate endpoint pairs, including after an arbitrary localization. -/
theorem localized_boundary_dvd_iff (n : ℕ) (S : Submonoid (row R n 0))
    (L : Type*) [CommRing L] [Algebra (row R n 0) L] [IsLocalization S L] (a : L) :
    algebraMap (row R n 0) L (boundary R n) ∣ a ↔
      ∀ i : Fin n, algebraMap (row R n 0) L (axis R n i) ∣ a := by
  let F := IsLocalization.mapFrameHom S L
  have h := congrArg (fun I => F I) (boundary_inf R n)
  rw [map_finset_inf] at h
  simp only [Finset.inf_univ_eq_iInf,F,IsLocalization.mapFrameHom_apply,
    Ideal.map_span,Set.image_singleton] at h
  rw [←Ideal.mem_span_singleton,h,Ideal.mem_iInf]
  change (∀ i, a ∈ F (Ideal.span {axis R n i})) ↔ _
  simp [F,Ideal.map_span,Ideal.mem_span_singleton]

/-- Identify the kernel of the localized facet map with divisibility in
the localized coordinate ring. The degree-zero module is the scalar ring. -/
theorem localized_differential_zero_iff (n : ℕ) (S : Submonoid (row R n 0))
    (L : Type*) [CommRing L] [Algebra (row R n 0) L] [IsLocalization S L] (a : L) :
    localizedDifferential R n 0 S ((IsLocalizedModule.iso S (Algebra.linearMap (row R n 0) L)).symm a) = 0 ↔
      ∀ i : Fin n, algebraMap (row R n 0) L (axis R n i) ∣ a := by
  let A : Type u := row R n 0
  let e := IsLocalizedModule.iso S (Algebra.linearMap A L)
  rw [← localized_boundary_dvd_iff R n S L]
  have hb : boundaryMap R n = boundary R n • (LinearMap.id : A →ₗ[A] A) := by ext; rfl
  rw [localized_kernel_zero R n S, hb, map_smul, IsLocalizedModule.map_id]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨e w, ?_⟩
    change boundary R n • w = e.symm a at hw
    have h := congrArg e hw
    rw [map_smul, e.apply_symm_apply] at h
    simpa only [Algebra.smul_def] using h.symm
  · rintro ⟨w,hw⟩
    refine ⟨e.symm w, e.injective ?_⟩
    change e (boundary R n • e.symm w) = e (e.symm a)
    rw [map_smul, e.apply_symm_apply, e.apply_symm_apply]
    simpa only [Algebra.smul_def] using hw.symm

end
end BinomialPowerSums.RelativeFaces
