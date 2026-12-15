import BinomialPowerSums.SignedPrescribedUniform
import BinomialPowerSums.DiscreteChebyshevExtension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending every finite independent block of signed harmonic velocities

The initial determinant need not use consecutive coefficients. Extract
an invertible minor from the given finite independent family, sort its
columns, and continue with higher indices. The exponential rates remain
strictly increasing, so the Schur complement argument applies again.
This permits arbitrarily many successive extensions.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension

open Finset Filter PowerSeries SignedHarmonicDigits OddHarmonicRank HarmonicRank
open scoped Topology PowerSeries
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A coefficient minor witnessing independence always exists. The
increasing index sequence is defined on all naturals for subsequent use. -/
theorem coefficient_minor {m : ℕ} (w : Fin m → ℚ⟦X⟧) (hw : LinearIndependent ℚ w) :
    ∃ c : ℕ → ℕ, StrictMono c ∧
      Matrix.det (fun i j : Fin m => -((coeff (c j.val) (w i):ℚ):ℝ)) ≠ 0 := by
  classical
  let u : ℕ → Fin m → ℚ := fun n i => -coeff n (w i)
  have hspan : Submodule.span ℚ (Set.range u) = ⊤ := by
    by_contra h
    obtain ⟨l,hl,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    let b := Pi.basisFun ℚ (Fin m)
    let a : Fin m → ℚ := fun i => l (b i)
    have he (v : Fin m → ℚ) : ∑ i,v i*a i=l v := by
      simpa only [map_sum,map_smul,smul_eq_mul,b,a,Pi.basisFun_repr] using
        congrArg l (b.sum_repr v)
    have hz : ∑ i,a i • w i=0 := by
      ext n
      have h0 : l (u n)=0 := hker (Submodule.subset_span (Set.mem_range_self n))
      rw [← he] at h0
      simpa only [u,map_sum,coeff_smul,smul_eq_mul,map_zero,neg_mul,
        Finset.sum_neg_distrib,neg_eq_zero,mul_comm] using h0
    have ha := Fintype.linearIndependent_iff.mp hw a hz
    apply hl
    apply LinearMap.ext
    intro v
    rw [← he]
    simp only [ha,mul_zero,Finset.sum_const_zero,LinearMap.zero_apply]
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℚ u
  let : Finite κ := hli.finite
  let := Fintype.ofFinite κ
  let S : Finset ℕ := univ.image a
  have hcard : S.card=m := by
    have h := finrank_span_eq_card hli
    rw [hsp,hspan] at h
    rw [show S=univ.image a by rfl,card_image_of_injective _ ha,card_univ]
    simpa using h.symm
  let e : Fin m → ℕ := S.orderEmbOfFin hcard
  have hm : StrictMono e := (S.orderEmbOfFin hcard).strictMono
  have hex (i : Fin m) : ∃ y,a y=e i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard i)
    exact ⟨j,hj⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply hm.injective
    rw [← hf,← hf,hij]
  let N := S.sup id
  let c : ℕ → ℕ := fun n => if h : n<m then e ⟨n,h⟩ else N+n+1
  have hc (i : Fin m) : c i.val=e i := dif_pos i.isLt
  have hmono : StrictMono c := by
    intro i j hij
    dsimp only [c]
    split_ifs with hi hj hj
    · exact hm (show (⟨i,hi⟩ : Fin m) < ⟨j,hj⟩ from hij)
    · have hle : e ⟨i,hi⟩ ≤ N := Finset.le_sup (f:=id)
        (Finset.orderEmbOfFin_mem S hcard ⟨i,hi⟩)
      omega
    · omega
    · omega
  let A : Matrix (Fin m) (Fin m) ℚ := fun i j => -coeff (c j.val) (w i)
  have hl : LinearIndependent ℚ A.col := by
    have he : A.col=(u ∘ a) ∘ f := by
      funext j i
      change -coeff (c j.val) (w i) = -coeff (a (f j)) (w i)
      rw [hc,hf]
    rw [he]
    exact hli.comp f hinj
  have hd : A.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hl))
  refine ⟨c,hmono,?_⟩
  have hdet : (A.det : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [show (A.det : ℝ)=(Rat.castHom ℝ) A.det by rfl, RingHom.map_det] at hdet
  have he : (Rat.castHom ℝ).mapMatrix A =
      (fun i j : Fin m => -((coeff (c j.val) (w i):ℚ):ℝ)) := by
    ext i j
    exact Rat.cast_neg _
  rw [he] at hdet
  exact hdet

private theorem coefficient_limit (k : ℕ) :
    Tendsto (fun s : ℕ => -((coeff k (halfReduced s) : ℚ) : ℝ) /
      (peak (2*k+1) : ℝ)^s) atTop
      (𝓝 (-(OddHarmonicRank.leading k*(peak (2*k+1) : ℝ)))) := by
  have hp : (peak (2*k+1) : ℝ) ≠ 0 := by
    exact_mod_cast (peak_pos (2*k+1)).ne'
  have h := ((OddHarmonicRank.quotient_limit k).mul_const (peak (2*k+1) : ℝ)).neg
  convert h using 1
  funext s
  rw [halfReduced_eq,pow_succ]
  field_simp [hp]

/-- A fixed independent family admits a uniform extension by every
increasing tuple of the requested size above one threshold. -/
theorem extend {m : ℕ} (s : Fin m → ℕ)
    (hs : LinearIndependent ℚ (fun i => halfReduced (s i))) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      LinearIndependent ℚ (fun z : Fin m ⊕ Fin n => halfReduced (Sum.elim s t z)) := by
  obtain ⟨c,hc,hdet⟩ := coefficient_minor _ hs
  let f : ℕ → ℕ → ℝ := fun k x => -((coeff (c k) (halfReduced x) : ℚ) : ℝ)
  let ρ : ℕ → ℝ := fun k => (peak (2*c k+1) : ℝ)
  let a : ℕ → ℝ := fun k => -(OddHarmonicRank.leading (c k)*ρ k)
  have hρ : StrictMono ρ := by
    intro i j hij
    change (peak (2*c i+1) : ℝ) < peak (2*c j+1)
    exact_mod_cast peak_strictMonoOn (by change 1 ≤ 2*c i+1; omega)
      (by change 1 ≤ 2*c j+1; omega) (by have := hc hij; omega : 2*c i+1 < 2*c j+1)
  have hρpos (k : ℕ) : 0 < ρ k := by
    change (0 : ℝ) < peak (2*c k+1)
    exact_mod_cast peak_pos (2*c k+1)
  have hapos (k : ℕ) : 0 < a k :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (OddHarmonicRank.leading_neg _) (hρpos k))
  obtain ⟨N,hN⟩ := DiscreteChebyshev.uniform_extension f ρ a hρ hρpos hapos
    (fun k => coefficient_limit (c k)) m n s hdet
  refine ⟨N,fun t ht hT => ?_⟩
  let P : ℚ⟦X⟧ →ₗ[ℚ] (ℕ → ℝ) :=
    LinearMap.pi fun k => -((Algebra.linearMap ℚ ℝ).comp (coeff (c k)))
  apply LinearIndependent.of_comp P
  exact (hN t ht hT).restrict_scalars' ℚ

end
end BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension
