import BinomialPowerSums.CartierFrameResidue

/-! # Descent of an adapted coframe to an arbitrary principal divisor

The quotient coframe is forced by the ambient basis: tangential vector fields
preserve (t) and descend, and their contractions separate the images of the
surviving ambient covectors. No algebra section of A → A/(t) is used.
-/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open scoped ExteriorAlgebra Classical
open KaehlerDifferential ProductLogResidue.SplitLaurent
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d : ℕ} {t : A}
variable (b : Module.Basis (Fin (d+1)) A Ω[A⁄K]) (hb : b 0 = D K A t)
private abbrev ρ : A →ₐ[K] DivisorRing t := Ideal.Quotient.mkₐ K _

private theorem tangent_kills_t (i : Fin d) : frameDerivative b i.succ t = 0 := by
  change b.coord i.succ (D K A t) = 0
  rw [← hb]
  simp [Module.Basis.coord_apply]

private def tangentLinear (i : Fin d) : DivisorRing t →ₗ[K] DivisorRing t :=
  let I := Ideal.span ({t} : Set A)
  let f : A →ₗ[K] DivisorRing t := (ρ (K:=K)).toLinearMap.comp (frameDerivative b i.succ).toLinearMap
  let h : I.restrictScalars K ≤ f.ker := by
    intro x hx
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton'.mp (show x ∈ I from hx)
    rw [← hz]
    change ρ (K:=K) (frameDerivative b i.succ (z*t)) = 0
    have ht : ρ (K:=K) t = (0 : DivisorRing t) := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Derivation.leibniz, tangent_kills_t b hb,smul_zero,zero_add,smul_eq_mul,map_mul,ht,zero_mul]
  ((I.restrictScalars K).liftQ f h).comp (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap

private theorem tangentLinear_mk (i : Fin d) (z : A) :
    tangentLinear b hb i (ρ (K:=K) z) = ρ (K:=K) (frameDerivative b i.succ z) := rfl

private def tangentDerivation (i : Fin d) : Derivation K (DivisorRing t) (DivisorRing t) where
  toLinearMap := tangentLinear b hb i
  map_one_eq_zero' := by
    change tangentLinear b hb i (ρ (K:=K) 1) = 0
    rw [tangentLinear_mk,map_one_eq_zero,map_zero]
  leibniz' x y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change tangentLinear b hb i (ρ (K:=K) (x*y)) =
      ρ (K:=K) x • tangentLinear b hb i (ρ (K:=K) y) + ρ (K:=K) y • tangentLinear b hb i (ρ (K:=K) x)
    simp only [tangentLinear_mk,Derivation.leibniz,smul_eq_mul,map_add,map_mul]

private abbrev cotMap := KaehlerDifferential.map K K A (DivisorRing t)
private def imageCovector (i : Fin d) : Ω[DivisorRing t⁄K] := cotMap (b i.succ)

private theorem dual_eval (i : Fin d) (x : Ω[A⁄K]) :
    (tangentDerivation b hb i).liftKaehlerDifferential (cotMap x) =
      ρ (K:=K) (b.coord i.succ x) := by
  let L := ((tangentDerivation b hb i).liftKaehlerDifferential.restrictScalars A).comp cotMap
  let R := (Algebra.linearMap A (DivisorRing t)).comp (b.coord i.succ)
  have h : L = R := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change (tangentDerivation b hb i).liftKaehlerDifferential
      (KaehlerDifferential.map K K A (DivisorRing t) (D K A a)) = _
    rw [KaehlerDifferential.map_D,Derivation.liftKaehlerDifferential_comp_D]
    rfl
  exact LinearMap.congr_fun h x

private theorem image_independent : LinearIndependent (DivisorRing t) (imageCovector b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have hc := congrArg (tangentDerivation b hb i).liftKaehlerDifferential h
  rw [map_sum,map_zero] at hc
  simp only [map_smul,imageCovector,dual_eval,Module.Basis.coord_apply,Module.Basis.repr_self] at hc
  simpa [Finsupp.single_apply, Fin.succ_inj, smul_eq_mul, apply_ite] using hc

private theorem image_span : ⊤ ≤ Submodule.span (DivisorRing t) (Set.range (imageCovector b)) := by
  let V := Submodule.span (DivisorRing t) (Set.range (imageCovector b))
  have spanEach (i : Fin (d+1)) : cotMap (b i) ∈ V := by
    induction i using Fin.cases with
    | zero =>
      have ht : ρ (K:=K) t = (0 : DivisorRing t) := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      change KaehlerDifferential.map K K A (DivisorRing t) (b 0) ∈ V
      rw [hb,KaehlerDifferential.map_D]
      change D K _ (ρ (K:=K) t) ∈ V
      rw [ht,map_zero]
      exact V.zero_mem
    | succ i => exact Submodule.subset_span ⟨i,rfl⟩
  intro x _
  obtain ⟨w,rfl⟩ := KaehlerDifferential.map_surjective_of_surjective K K A (DivisorRing t)
    Ideal.Quotient.mk_surjective x
  rw [← b.sum_repr w,map_sum]
  apply V.sum_mem
  intro i _
  rw [map_smul]
  exact (V.restrictScalars A).smul_mem _ (spanEach i)

/-- Closed coframe on A/(t) induced by a free cotangent frame starting with dt. -/
def divisorBasis : Module.Basis (Fin d) (DivisorRing t) Ω[DivisorRing t⁄K] :=
  Module.Basis.mk (image_independent b hb) (image_span b hb)

/-- An ambient closed coframe starting with dt supplies all coframe data for
the nonsplit Cartier residue sequence. -/
def Frame.ofAmbient (ht : Function.Injective (t * ·))
    (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) : Frame K A t d where
  ambient := b
  divisor := divisorBasis b hb
  regular := ht
  normal := hb
  tangent i := (Module.Basis.mk_apply _ _ i).symm
  closed := hc

end
end BinomialPowerSums.CartierFrameResidue
