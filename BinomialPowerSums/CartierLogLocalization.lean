import BinomialPowerSums.EtaleDerivations
import BinomialPowerSums.LogBoundaryDifferential
import BinomialPowerSums.SplitExteriorPullback
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Intrinsic logarithmic weights on an arbitrary adapted principal chart

For A → A[1/t], a free ambient cotangent basis beginning with dt gives a
localized basis beginning with dlog t. The intrinsic span of wedges with
at most one logarithmic entry consists precisely of the forms whose
coefficients in this basis come from A. No coordinates on A/(t) are needed.
-/

namespace BinomialPowerSums.CartierLogLocalization
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary
open scoped ExteriorAlgebra Classical
variable {K A S : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable [Algebra A S] [IsScalarTower K A S] {d n : ℕ} {t : A} [IsLocalization.Away t S]
variable (b : Module.Basis (Fin (d+1)) A Ω[A⁄K]) (hb : b 0 = D K A t)

def equation (t : A) [IsLocalization.Away t S] : Sˣ := (IsLocalization.Away.algebraMap_isUnit t).unit

@[simp] theorem equation_val (t : A) [IsLocalization.Away t S] :
    (equation (S:=S) t : S) = algebraMap A S t := IsUnit.unit_spec _

private def scale (t : A) [IsLocalization.Away t S] (i : Fin (d+1)) : Sˣ :=
  if i = 0 then (equation t)⁻¹ else 1

/-- Localize the ambient Kähler coframe and replace dt by dlog t. -/
def logBasis : Module.Basis (Fin (d+1)) S Ω[S⁄K] :=
  (b.ofIsLocalizedModule S (Submonoid.powers t) (KaehlerDifferential.map K K A S)).unitsSMul (scale t)

include hb in
theorem logBasis_zero : logBasis (S:=S) (t:=t) b 0 = dlog (K:=K) (equation t) := by
  simp [logBasis,Module.Basis.unitsSMul_apply, scale, hb,KaehlerDifferential.map_D,dlog,Units.smul_def]

theorem logBasis_succ (i : Fin d) :
    logBasis (S:=S) (t:=t) b i.succ = KaehlerDifferential.map K K A S (b i.succ) := by
  simp [logBasis,Module.Basis.unitsSMul_apply,scale]

/-- Image of the regular coefficient ring inside the localization. -/
private def chart : Submodule A S := Submodule.span A {(1:S)}
private theorem chart_iff {z : S} :
    z ∈ chart (A:=A) ↔ ∃ a:A, algebraMap A S a=z := by
  rw [chart,Submodule.mem_span_singleton]
  simp only [Algebra.smul_def,mul_one]

/-- Restriction of any ambient Kähler one-form is regular for the boundary lattice. -/
theorem map_form_regular (z : Ω[A⁄K]) :
    KaehlerDifferential.map K K A S z ∈ regularOne (A:=A) := by
  have hz := (span_range_derivation K A).ge (show z ∈ ⊤ from trivial)
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨a,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The normal logarithmic field on the open restricts to t∂₀ on the chart. -/
theorem normal_field (a : A) :
    frameDerivative (logBasis (S:=S) (t:=t) b) 0 (algebraMap A S a) =
      (equation (S:=S) t : S) * algebraMap A S (frameDerivative b 0 a) := by
  change (logBasis (S:=S) (t:=t) b).repr (D K S (algebraMap A S a)) 0 = _
  rw [← KaehlerDifferential.map_D K K A S,logBasis,Module.Basis.repr_unitsSMul,
    Module.Basis.ofIsLocalizedModule_repr_apply]
  simp [scale,Units.smul_def,smul_eq_mul,frameDerivative,Module.Basis.coord_apply]

/-- Each tangential field on the open extends the corresponding ambient field. -/
theorem tangent_field (i : Fin d) (a : A) :
    frameDerivative (logBasis (S:=S) (t:=t) b) i.succ (algebraMap A S a) =
      algebraMap A S (frameDerivative b i.succ a) := by
  change (logBasis (S:=S) (t:=t) b).repr (D K S (algebraMap A S a)) i.succ = _
  rw [← KaehlerDifferential.map_D K K A S,logBasis,Module.Basis.repr_unitsSMul,
    Module.Basis.ofIsLocalizedModule_repr_apply]
  simp [scale,frameDerivative,Module.Basis.coord_apply]

include hb in
private theorem tangent_vanish (i : Fin d) : frameDerivative b i.succ t = 0 := by
  change b.coord i.succ (D K A t) = 0
  rw [← hb]
  simp [Module.Basis.coord_apply]

include hb in
/-- The log-dual fields commute after localization. -/
theorem logBasis_closed (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (i j : Fin (d+1)) : Function.Commute (frameDerivative (logBasis (S:=S) (t:=t) b) i)
      (frameDerivative (logBasis (S:=S) (t:=t) b) j) := by
  let : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers t)
  let δ := frameDerivative (logBasis (S:=S) (t:=t) b)
  have comm (i j : Fin (d+1)) (a : A) : δ i (δ j (algebraMap A S a)) =
      δ j (δ i (algebraMap A S a)) := by
    change frameDerivative _ i (frameDerivative _ j _) = _
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [δ,normal_field,tangent_field,equation_val,Derivation.leibniz,smul_eq_mul,
          tangent_vanish b hb,map_zero,mul_zero,add_zero,hc 0 j.succ a]
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [δ,normal_field,tangent_field,equation_val,Derivation.leibniz,smul_eq_mul,
          tangent_vanish b hb,map_zero,mul_zero,add_zero,hc i.succ 0 a]
      | succ j =>
        simp only [δ,tangent_field,hc i.succ j.succ a]
  have het : ⁅δ i,δ j⁆ = 0 := by
    apply RelativePeriodAlgebra.etale_derivation_ext (A:=A) S
    intro a
    simp only [Derivation.commutator_apply,comm i j a,sub_self,Derivation.zero_apply]
  exact fun a => sub_eq_zero.mp (Derivation.congr_fun het a)

private theorem coeff_D (i : Fin (d+1)) (a : A) :
    (logBasis (S:=S) (t:=t) b).coord i (D K S (algebraMap A S a)) ∈ chart (A:=A) := by
  change (logBasis (S:=S) (t:=t) b).repr (D K S (algebraMap A S a)) i ∈ _
  rw [← KaehlerDifferential.map_D K K A S,logBasis, Module.Basis.repr_unitsSMul,
    Module.Basis.ofIsLocalizedModule_repr_apply]
  by_cases hi : i=0
  · subst i
    refine chart_iff.mpr ⟨t * b.repr (D K A a) 0,?_⟩
    simp [scale,map_mul,Units.smul_def,smul_eq_mul]
  · refine chart_iff.mpr ⟨b.repr (D K A a) i,?_⟩
    simp [scale,hi]

private theorem coeff_regular (i : Fin (d+1)) {x : Ω[S⁄K]} (hx : x∈regularOne (A:=A)) :
    (logBasis (S:=S) (t:=t) b).coord i x ∈ chart (A:=A) := by
  let f := ((logBasis (S:=S) (t:=t) b).coord i).restrictScalars A
  have h : regularOne (K:=K) (A:=A) (S:=S) ≤ (chart (A:=A)).comap f :=
    Submodule.span_le.mpr (fun _ ⟨a,ha⟩ => ha ▸ coeff_D b i a)
  exact h hx

include hb in
private theorem coeff_log (i : Fin (d+1)) {x : Ω[S⁄K]}
    (hx : x∈logOne (A:=A) (fun _ : Unit => equation (S:=S) t)) :
    (logBasis (S:=S) (t:=t) b).coord i x ∈ chart (A:=A) := by
  let f := ((logBasis (S:=S) (t:=t) b).coord i).restrictScalars A
  have h : logOne (K:=K) (A:=A) (fun _ : Unit => equation (S:=S) t) ≤ (chart (A:=A)).comap f := by
    apply sup_le
    · exact fun _ hr => coeff_regular b i hr
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,rfl⟩
      change (logBasis (t:=t) b).coord i (dlog (K:=K) (equation (S:=S) t)) ∈ chart (A:=A)
      rw [← logBasis_zero b hb,Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hi : i=0
      · subst i
        simpa only [Finsupp.single_eq_same] using (chart_iff.mpr ⟨1,map_one _⟩ : (1:S)∈chart (A:=A))
      · simp [hi]
  exact h hx

private theorem chart_det (M : Matrix (Fin n) (Fin n) S) (h : ∀ i j, M i j ∈ chart (A:=A)) :
    M.det ∈ chart (A:=A) := by
  choose p hp using (fun i j => chart_iff.mp (h i j))
  let N : Matrix (Fin n) (Fin n) A := Matrix.of p
  have hN : (algebraMap A S).mapMatrix N = M := Matrix.ext hp
  exact chart_iff.mpr ⟨N.det,by rw [RingHom.map_det,hN]⟩

private def lattice : Submodule A (⋀[S]^n Ω[S⁄K]) where
  carrier := {x | ∀ s, formCoordinates (logBasis (S:=S) (t:=t) b) n x s ∈ chart (A:=A)}
  zero_mem' s := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' hx hy s := by rw [map_add]; exact Submodule.add_mem _ (hx s) (hy s)
  smul_mem' a x hx s := by
    rw [← IsScalarTower.algebraMap_smul S a,map_smul,Pi.smul_apply,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ a (hx s)

include hb in
private theorem weight_le_lattice (w : ℕ) : weight (K:=K) (A:=A) (fun _ : Unit => equation (S:=S) t) n w ≤
    lattice (t:=t) b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,J,_,hl,hr,rfl⟩ s
  rw [formCoordinates_wedge]
  apply chart_det
  intro i j
  by_cases h : i∈J
  · exact coeff_log b hb _ (hl i h)
  · exact coeff_regular b _ (hr i h)

private abbrev basisWedges (n : ℕ) :=
  ((logBasis (S:=S) (t:=t) b).exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm

include hb in
private theorem basis_wedge_mem (s : Fin n ↪o Fin (d+1)) :
    basisWedges (S:=S) (t:=t) b n s ∈ weight (A:=A) (fun _ : Unit => equation t) n 1 := by
  have ht (i : Fin (d+1)) (hi : i ≠ 0) : (logBasis (S:=S) (t:=t) b) i ∈ regularOne (A:=A) := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    rw [logBasis_succ]
    exact map_form_regular _
  simp only [basisWedges,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def]
  apply Submodule.subset_span
  by_cases h : ∃ j, s j=0
  · obtain ⟨j,hj⟩ := h
    refine ⟨_,{j},by simp,?_,?_,rfl⟩
    · intro i hi
      rw [Finset.mem_singleton.mp hi,hj,logBasis_zero b hb]
      exact (le_sup_right : _ ≤ logOne (K:=K) (A:=A) (fun _ : Unit => equation (S:=S) t))
        (Submodule.subset_span ⟨(),rfl⟩)
    · intro i hi
      exact ht _ (fun e => hi (Finset.mem_singleton.mpr (s.injective (e.trans hj.symm))))
  · exact ⟨_,∅,by simp,by simp,fun j _ => ht _ (fun e=>h ⟨j,e⟩),rfl⟩

include hb in
/-- On a single nonsplit adapted divisor, the logarithmic weight consists
exactly of forms with chart-regular coefficients in the genuine Kähler log frame. -/
theorem weight_iff_regular_coefficients (w : ℕ) (hw : 1≤w) (x : ⋀[S]^n Ω[S⁄K]) :
    x ∈ weight (A:=A) (fun _ : Unit => equation t) n w ↔
    ∀ s, ∃ a:A, algebraMap A S a = formCoordinates (logBasis (S:=S) (t:=t) b) n x s := by
  constructor
  · intro hx s
    exact chart_iff.mp (weight_le_lattice b hb w hx s)
  · intro h
    let _ := Fintype.ofFinite (Fin n ↪o Fin (d+1))
    rw [← (basisWedges (S:=S) (t:=t) b n).sum_equivFun x]
    apply Submodule.sum_mem
    intro s _
    change formCoordinates (logBasis (S:=S) (t:=t) b) n x s • basisWedges b n s ∈ _
    obtain ⟨a,ha⟩ := h s
    rw [← ha,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ a (weight_mono _ _ hw (basis_wedge_mem b hb s))

end
end BinomialPowerSums.CartierLogLocalization
