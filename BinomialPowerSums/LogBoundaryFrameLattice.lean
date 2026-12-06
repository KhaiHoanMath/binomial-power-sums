import BinomialPowerSums.LogBoundaryDifferential
import BinomialPowerSums.SplitExteriorPullback

/-! # Logarithmic lattices from a finite Kähler coframe

Suppose each coframe vector is a regular or logarithmic one-form and
the coordinates of the logarithmic generators are chart-regular. Then
all exterior powers of the intrinsic logarithmic lattice are obtained
by imposing exactly the same condition on their coefficients. -/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham
open scoped ExteriorAlgebra Classical
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}

private abbrev scalars : Submodule A S := (Algebra.linearMap A S).range

private theorem coeff_log_of_generators (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : J → Sˣ)
    (hreg : ∀ i a, ∃ c:A, algebraMap A S c = frameDerivative b i (algebraMap A S a))
    (hlog : ∀ i j, ∃ c:A, algebraMap A S c = b.coord i (dlog (K:=K) (u j)))
    (i : Fin d) (x : Ω[S⁄K]) (hx : x∈logOne (A:=A) u) : b.coord i x ∈ scalars (A:=A) := by
  let f := (b.coord i).restrictScalars A
  have h : logOne (K:=K) (A:=A) u ≤ (scalars (A:=A)).comap f := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact hreg i a
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hlog i j
  exact h hx

/-- The logarithmic coordinates of all chart one-forms are regular
once this holds on exact regular forms and the logarithms of the equations. -/
theorem logOne_coefficients (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : J → Sˣ)
    (hreg : ∀ i a, ∃ c:A, algebraMap A S c = frameDerivative b i (algebraMap A S a))
    (hlog : ∀ i j, ∃ c:A, algebraMap A S c = b.coord i (dlog (K:=K) (u j)))
    (i : Fin d) (x : Ω[S⁄K]) (hx : x∈logOne (A:=A) u) :
    ∃ a:A, algebraMap A S a=b.coord i x := coeff_log_of_generators b u hreg hlog i x hx

private theorem determinant_scalars {n : ℕ} (M : Matrix (Fin n) (Fin n) S)
    (hm : ∀ i j, M i j∈scalars (A:=A)) : M.det∈scalars (A:=A) := by
  choose c hc using hm
  let N : Matrix (Fin n) (Fin n) A := Matrix.of c
  have he : (algebraMap A S).mapMatrix N = M := Matrix.ext hc
  exact ⟨N.det,by change algebraMap A S N.det = _; rw [RingHom.map_det,he]⟩

private def frameScalars (b : Module.Basis (Fin d) S Ω[S⁄K]) (n : ℕ) : Submodule A (⋀[S]^n Ω[S⁄K]) where
  carrier := {x | ∀ s, formCoordinates b n x s∈scalars (A:=A)}
  zero_mem' s := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' hx hy s := by rw [map_add]; exact Submodule.add_mem _ (hx s) (hy s)
  smul_mem' a _ hx s := by
    rw [← IsScalarTower.algebraMap_smul S a,map_smul,Pi.smul_apply,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ a (hx s)

private abbrev wedgeBasis (b : Module.Basis (Fin d) S Ω[S⁄K]) (n : ℕ) :=
  (b.exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm

/-- At weight d, where d is the rank of the coframe, the exterior
logarithmic lattice consists exactly of forms with regular coefficients. -/
theorem fullWeight_iff_coefficients (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : J → Sˣ)
    (hreg : ∀ i a, ∃ c:A, algebraMap A S c = frameDerivative b i (algebraMap A S a))
    (hlog : ∀ i j, ∃ c:A, algebraMap A S c = b.coord i (dlog (K:=K) (u j)))
    (hB : ∀ i, b i∈logOne (A:=A) u) (n : ℕ) (x : ⋀[S]^n Ω[S⁄K]) :
    x∈weight (A:=A) u n d ↔ ∀ s, ∃ a:A, algebraMap A S a = formCoordinates b n x s := by
  constructor
  · intro hx s
    have h : weight (K:=K) (A:=A) u n d ≤ frameScalars (A:=A) b n := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,J,_,hl,hr,rfl⟩ s
      rw [formCoordinates_wedge]
      apply determinant_scalars
      intro i j
      apply coeff_log_of_generators b u hreg hlog
      by_cases hi : i∈J
      · exact hl i hi
      · exact (le_sup_left : regularOne (K:=K) (A:=A) (S:=S) ≤ logOne (A:=A) u) (hr i hi)
    exact h hx s
  · intro h
    let _ := Fintype.ofFinite (Fin n ↪o Fin d)
    rw [← (wedgeBasis b n).sum_equivFun x]
    apply Submodule.sum_mem
    intro s _
    change formCoordinates b n x s • wedgeBasis b n s ∈ _
    obtain ⟨a,ha⟩ := h s
    rw [← ha,IsScalarTower.algebraMap_smul]
    apply Submodule.smul_mem
    simp only [wedgeBasis,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
      exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def]
    apply Submodule.subset_span
    refine ⟨_,Finset.univ,?_,fun i _ => hB _,by simp,rfl⟩
    simpa using Fintype.card_le_of_injective s s.injective

end
end BinomialPowerSums.LogBoundary
