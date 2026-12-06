import BinomialPowerSums.CartierIntrinsicExact
import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Poincaré residue is independent of the adapted coframe

A regular form η on the chart gives dlog(t) ∧ j*η on the complement. Its
residue is i*η for every adapted coframe. These elements lift every divisor
form. Together with the intrinsic kernel criterion this determines residue
uniquely, independently of the auxiliary frame used to compute it. -/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CartierLogLocalization
open scoped ExteriorAlgebra Classical
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable [Algebra A S] [IsScalarTower K A S] {d n : ℕ} {t : A} [IsLocalization.Away t S]
local notation "vL" => (fun _ : Unit => equation (S:=S) t)

private def leftWedge (n : ℕ) (x : Ω[S⁄K]) : (⋀[S]^n Ω[S⁄K]) →ₗ[S] ⋀[S]^(n+1) Ω[S⁄K] :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti S (n+1)).curryLeft x)

private theorem leftWedge_decomposable (x : Ω[S⁄K]) (w : Fin n → Ω[S⁄K]) :
    leftWedge n x (exteriorPower.ιMulti S n w) = exteriorPower.ιMulti S (n+1) (Fin.cons x w) := by
  rw [leftWedge,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private def wedgeOnComplement (n : ℕ) : (⋀[A]^n Ω[A⁄K]) →ₗ[A] ⋀[S]^(n+1) Ω[S⁄K] :=
  ((leftWedge n (dlog (K:=K) (equation (S:=S) t))).restrictScalars A).comp (exteriorPullback K A S n)

private theorem regular_pullback_one (η : Ω[A⁄K]) :
    KaehlerDifferential.map K K A S η ∈ regularOne (A:=A) := by
  have h := (span_range_derivation K A).ge (show η ∈ ⊤ from trivial)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨a,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

private theorem wedgeOnComplement_mem (η : ⋀[A]^n Ω[A⁄K]) :
    wedgeOnComplement (t:=t) n η ∈ weight (A:=A) vL (n+1) 1 := by
  have h : η ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n (M:=Ω[A⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    change leftWedge _ _ (exteriorPullback K A S _ _) ∈ _
    rw [exteriorPullback_wedge,leftWedge_decomposable]
    apply Submodule.subset_span
    refine ⟨_,{0},by simp,?_,?_,rfl⟩
    · intro i hi
      rw [Finset.mem_singleton.mp hi,Fin.cons_zero]
      exact (le_sup_right : _ ≤ logOne (K:=K) (A:=A) vL) (Submodule.subset_span ⟨(),rfl⟩)
    · intro i hi
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr (fun e => hi (Finset.mem_singleton.mpr e))
      change KaehlerDifferential.map K K A S (w j) ∈ _
      exact regular_pullback_one _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

def normalExtension (n : ℕ) :
    (⋀[A]^n Ω[A⁄K]) →ₗ[K] weightSpace (K:=K) (A:=A) vL (n+1) 1 :=
  ((wedgeOnComplement (t:=t) n).restrictScalars K).codRestrict _ (wedgeOnComplement_mem (t:=t))

private theorem normal_coefficient (b : Module.Basis (Fin (d+1)) S Ω[S⁄K])
    (w : ⋀[S]^n Ω[S⁄K]) (s : Fin n ↪o Fin d) :
    formCoordinates b (n+1) (leftWedge n (b 0) w) (normalTuple s) =
      formCoordinates b n w (tangentTuple s) := by
  have h : w ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S n (M:=Ω[S⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z,rfl⟩ := hw
    rw [leftWedge_decomposable,formCoordinates_wedge,Matrix.det_succ_row_zero,Fin.sum_univ_succ,formCoordinates_wedge]
    have h0 : ∀ i : Fin n, (b.coord ((normalTuple s) i.succ)) (b 0) = 0 := by
      intro i
      change (b.coord (s i).succ) (b 0) = 0
      simp [Module.Basis.coord_apply]
    simp only [Matrix.of_apply,Fin.cons_zero,h0,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
      Fin.val_zero,pow_zero,one_mul]
    change (b.coord 0 (b 0)) * _ = _
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same,one_mul]
    congr 1
    ext i j
    change b.coord (normalTuple s ((0:Fin (n+1)).succAbove j)) (z i) = b.coord (s j).succ (z i)
    simp [normalTuple]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | smul a x _ hx => simp only [map_smul,Pi.smul_apply,hx]

variable (F : Frame K A t d)
local notation "bL" => (logBasis (S:=S) (t:=t) F.ambient)

private theorem tangential_incl (η : ⋀[A]^n Ω[A⁄K]) (s : Fin n ↪o Fin d) :
    incl F n η (tangentTuple s) = formCoordinates F.ambient n η (tangentTuple s) := by
  change @ite A (∃ i, tangentTuple s i=0) _ t 1 * _ = _
  have h : ¬∃ i, tangentTuple s i=0 := fun ⟨_,hz⟩ => Fin.succ_ne_zero _ hz
  rw [if_neg h,one_mul]

/-- The normalization formula for Poincaré residue on logarithmic generators. -/
theorem intrinsicResidue_normalExtension (n : ℕ) (η : ⋀[A]^n Ω[A⁄K]) :
    intrinsicResidue (S:=S) F n (normalExtension (t:=t) n η) = exteriorPullback K A (DivisorRing t) n η := by
  obtain ⟨z,hz⟩ := (intrinsicLogEquiv (S:=S) F (n+1)).surjective (normalExtension (t:=t) n η)
  have coord (s : Fin n ↪o Fin d) : z (normalTuple s) = formCoordinates F.ambient n η (tangentTuple s) := by
    have hr : Function.Injective (algebraMap A S) := by
      apply IsLocalization.injective S (M:=Submonoid.powers t)
      exact Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp
        ⟨F.regular,fun x y e => F.regular (by simpa only [mul_comm] using e)⟩)
    apply hr
    have eq := congrArg (fun x => formCoordinates bL (n+1) x.val (normalTuple s)) hz
    change formCoordinates bL (n+1) (onComplement F (n+1) z) _ =
      formCoordinates bL (n+1) (leftWedge n (dlog (equation t)) (exteriorPullback K A S n η)) _ at eq
    rw [onComplement_coords,← logBasis_zero F.ambient F.normal,normal_coefficient,
      ← onComplement_incl F n η,onComplement_coords,tangential_incl] at eq
    exact eq
  rw [← hz]
  change residue F n ((intrinsicLogEquiv _ _).symm ((intrinsicLogEquiv _ _) z)) = _
  rw [LinearEquiv.symm_apply_apply]
  apply (formCoordinates F.divisor n).injective
  funext s
  rw [residue_coords,coord,pullback_coords]

include F in
/-- Every regular exterior form of the divisor lifts to its ambient chart. -/
theorem divisorPullback_surjective (n : ℕ) : Function.Surjective (exteriorPullback K A (DivisorRing t) n) := by
  intro η
  have hi : Function.Injective (@tangentTuple d n) := by
    intro s z h
    apply DFunLike.ext
    intro i
    exact Fin.succ_injective _ (congrArg (fun y : Fin n ↪o Fin (d+1) => y i) h)
  choose f hf using fun s : Fin n ↪o Fin d =>
    Ideal.Quotient.mk_surjective (I:=Ideal.span ({t} : Set A)) (formCoordinates F.divisor n η s)
  refine ⟨(formCoordinates F.ambient n).symm (Function.extend tangentTuple f 0), (formCoordinates F.divisor n).injective ?_⟩
  funext s
  rw [pullback_coords,LinearEquiv.apply_symm_apply,hi.extend_apply]
  exact hf s

/-- The concrete map on intrinsic logarithmic forms is independent of the
chosen adapted coframe, including in degree one (functions on the divisor). -/
theorem intrinsicResidue_independent {e : ℕ} (G : Frame K A t e) (n : ℕ) :
    intrinsicResidue (S:=S) F n = intrinsicResidue (S:=S) G n := by
  apply LinearMap.ext
  intro x
  obtain ⟨η,hη⟩ := divisorPullback_surjective F n (intrinsicResidue F n x)
  let y := normalExtension (S:=S) (t:=t) n η
  have hF : intrinsicResidue F n y = intrinsicResidue F n x := (intrinsicResidue_normalExtension F n η).trans hη
  have hz : intrinsicResidue F n (x-y)=0 := by rw [map_sub,hF,sub_self]
  have hh := (intrinsicResidue_exact F n (x-y)).mp hz
  have h := (intrinsicResidue_exact G n (x-y)).mpr hh
  rw [map_sub,sub_eq_zero] at h
  exact hη.symm.trans ((intrinsicResidue_normalExtension G n η).symm.trans h.symm)

end
end BinomialPowerSums.CartierFrameResidue
