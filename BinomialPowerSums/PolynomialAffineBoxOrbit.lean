import BinomialPowerSums.PolynomialOrbitIndependence

/-!
# Algebraic independence from an affine constant box orbit

It suffices for the automorphism orbit of a tuple to contain the image
of the constant box with every coordinate nonzero under a surjective
affine map. This version allows particular solution columns to retain
their offsets while homogeneous columns move through nonzero vectors.
-/

namespace BinomialPowerSums.PolynomialOrbit

open MvPolynomial
noncomputable section

variable {C K L ι : Type*} [Field C] [Infinite C] [Field K] [Field L]
  [Algebra C L] [Algebra K L] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem eq_zero_of_constant_box_values (p : MvPolynomial ι L)
    (hp : ∀ c : ι → C, (∀ i, c i ≠ 0) →
      eval (fun i => algebraMap C L (c i)) p = 0) : p = 0 := by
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
  simpa only [he,map_zero] using hp c hc

/-- An affine image of the nonzero constant box in the automorphism
orbit forces algebraic independence over the fixed base field. -/
theorem independent_of_affine_constant_box_orbit
    (T : (ι → L) →ₗ[L] (ι → L)) (hT : Function.Surjective T)
    (b u : ι → L)
    (horbit : ∀ c : ι → C, (∀ i, c i ≠ 0) → ∃ σ : L ≃ₐ[K] L,
      (fun i => σ (u i)) = b + T (fun i => algebraMap C L (c i))) :
    AlgebraicIndependent K u := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hp
  let forms : ι → MvPolynomial ι L := fun i => MvPolynomial.C (b i) + linearForms T i
  let q : MvPolynomial ι L :=
    eval₂Hom (MvPolynomial.C.comp (algebraMap K L)) forms p
  have hqeval (x : ι → L) : eval x q = aeval (b + T x) p := by
    change eval x (eval₂ (MvPolynomial.C.comp (algebraMap K L)) forms p) = _
    rw [eval_eval₂]
    have hc : (eval x).comp (MvPolynomial.C.comp (algebraMap K L)) = algebraMap K L := by
      ext a
      simp
    rw [hc]
    simp only [forms,map_add,eval_C,eval_linearForms,aeval_def]
    rfl
  have hq : q = 0 := eq_zero_of_constant_box_values (C := C) q (by
    intro c hc
    obtain ⟨σ,hσ⟩ := horbit c hc
    rw [hqeval, ← hσ]
    have hh := MvPolynomial.comp_aeval_apply (f := u) σ.toAlgHom p
    rw [hp,map_zero] at hh
    exact hh.symm)
  have hzero (x : ι → L) : aeval x p = 0 := by
    obtain ⟨y,hy⟩ := hT (x-b)
    have he : b+T y=x := by
      rw [hy]
      funext i
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    rw [← he,← hqeval,hq,map_zero]
  apply MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
  rw [map_zero]
  let : Infinite L := Infinite.of_injective (algebraMap C L) (algebraMap C L).injective
  apply MvPolynomial.funext
  intro x
  simpa only [eval_map,aeval_def,map_zero] using hzero x

end
end BinomialPowerSums.PolynomialOrbit
