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

include hb in
private theorem tangent_kills_t (i : Fin d) : frameDerivative b i.succ t = 0 := by
  change b.coord i.succ (D K A t) = 0
  rw [← hb]
  simp [Module.Basis.coord_apply]

include hb in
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

include hb in
private theorem tangentLinear_mk (i : Fin d) (z : A) :
    tangentLinear b hb i (ρ (K:=K) z) = ρ (K:=K) (frameDerivative b i.succ z) := rfl

include hb in
private def tangentDerivation (i : Fin d) : Derivation K (DivisorRing t) (DivisorRing t) where
  toLinearMap := tangentLinear b hb i
  map_one_eq_zero' := by
    change tangentLinear b hb i (ρ (K:=K) 1) = 0
    rw [tangentLinear_mk,(frameDerivative b i.succ).map_one_eq_zero,map_zero]
  leibniz' x y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change tangentLinear b hb i (ρ (K:=K) (x*y)) =
      ρ (K:=K) x • tangentLinear b hb i (ρ (K:=K) y) + ρ (K:=K) y • tangentLinear b hb i (ρ (K:=K) x)
    rw [tangentLinear_mk b hb i (x*y),tangentLinear_mk b hb i y,tangentLinear_mk b hb i x,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]

private abbrev cotMap := KaehlerDifferential.map K K A (DivisorRing t)
private def imageCovector (i : Fin d) : Ω[DivisorRing t⁄K] := cotMap (b i.succ)

include hb in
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

include hb in
private theorem image_independent : LinearIndependent (DivisorRing t) (imageCovector (t:=t) b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have hc := congrArg (tangentDerivation b hb i).liftKaehlerDifferential h
  rw [map_sum,map_zero] at hc
  simp only [map_smul,imageCovector,dual_eval,Module.Basis.coord_apply,Module.Basis.repr_self] at hc
  simpa [Finsupp.single_apply, Fin.succ_inj, smul_eq_mul, apply_ite] using hc

include hb in
private theorem image_span : ⊤ ≤ Submodule.span (DivisorRing t) (Set.range (imageCovector (t:=t) b)) := by
  let V := Submodule.span (DivisorRing t) (Set.range (imageCovector (t:=t) b))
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

include hb in
/-- Closed coframe on A/(t) induced by a free cotangent frame starting with dt. -/
def divisorBasis : Module.Basis (Fin d) (DivisorRing t) Ω[DivisorRing t⁄K] :=
  Module.Basis.mk (image_independent b hb) (image_span b hb)

include hb in
/-- An ambient closed coframe starting with dt supplies all coframe data for
the nonsplit Cartier residue sequence. -/
def Frame.ofAmbient (ht : Function.Injective (t * ·))
    (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) : Frame K A t d where
  ambient := b
  divisor := divisorBasis b hb
  regular := ht
  normal := hb
  tangent i := by
    change imageCovector (t:=t) b i = (divisorBasis b hb) i
    exact (Module.Basis.mk_apply (image_independent b hb) (image_span b hb) i).symm
  closed := hc


/-- A Kähler basis of exact differentials has commuting dual derivations. -/
theorem exactFrame_commutes {e : ℕ} (c : Module.Basis (Fin e) A Ω[A⁄K]) (x : Fin e → A)
    (h : ∀ i, c i = D K A (x i)) (i j : Fin e) :
    Function.Commute (frameDerivative c i) (frameDerivative c j) := by
  have constant (V : Derivation K A A) (v k : Fin e) :
      V (frameDerivative c v (x k)) = 0 := by
    change V (c.coord v (D K A (x k))) = 0
    rw [← h k,Module.Basis.coord_apply,Module.Basis.repr_self]
    by_cases e : k=v
    · subst k
      simp
    · simp [e]
  let δ := ⁅frameDerivative c i,frameDerivative c j⁆
  have hz : δ.liftKaehlerDifferential = 0 := by
    apply c.ext
    intro k
    rw [h k,Derivation.liftKaehlerDifferential_comp_D,LinearMap.zero_apply]
    change frameDerivative c i (frameDerivative c j (x k)) - frameDerivative c j (frameDerivative c i (x k)) = 0
    rw [constant,constant,sub_zero]
  intro a
  have e := LinearMap.congr_fun hz (D K A a)
  rw [Derivation.liftKaehlerDifferential_comp_D,LinearMap.zero_apply] at e
  exact sub_eq_zero.mp e

include hb in
/-- A regular parameter and an ambient basis of exact differentials suffice
for the logarithmic residue sequence on the chart. -/
def Frame.ofParameters (x : Fin (d+1) → A) (h : ∀ i, b i = D K A (x i))
    (ht : Function.Injective (t * ·)) : Frame K A t d :=
  Frame.ofAmbient (b:=b) (hb:=hb) ht (exactFrame_commutes b x h)

end
end BinomialPowerSums.CartierFrameResidue
