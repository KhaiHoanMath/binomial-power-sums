import BinomialPowerSums.SeedJordanReflection
import BinomialPowerSums.SeedGaloisDeterminant

/-!
# Transporting a variation from a local fundamental system

Two frames of the same differential equation may be defined in entirely
different fields, with different embeddings of the parameter. Differential
simplicity and comparison of solution rings yield an isomorphism of the
generated fields. Passing to the constant change of basis transports
rank-one variation to the original Galois representation.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open DifferentialMatrix
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter baseAlgebra inclusionAlgebra baseTower
  differential differentialAlgebra constantAlgebra constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra ℂ E] [Algebra ℂ F] [Differential E] [Differential F] [IsScalarTower ℂ K E]
  [IsScalarTower ℂ K F] [DifferentialAlgebra K E] [DifferentialAlgebra K F]
  (B : Frame n E) (C : Frame n F)

omit [Algebra ℂ E] [Algebra ℂ F] [IsScalarTower ℂ K E] [IsScalarTower ℂ K F]
  [DifferentialAlgebra K E] [DifferentialAlgebra K F] in
private theorem extend_differential
    {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra R E] [Algebra S F]
    [IsScalarTower K R E] [IsScalarTower K S F] [IsFractionRing R E] [IsFractionRing S F]
    [Differential R] [Differential S] [DifferentialAlgebra R E] [DifferentialAlgebra S F]
    (e : R ≃ₐ[K] S) (he : ∀ a, e a′ = (e a)′) (x : E) :
    (IsFractionRing.algEquivOfAlgEquiv e : E ≃ₐ[K] F) x′ =
      ((IsFractionRing.algEquivOfAlgEquiv e : E ≃ₐ[K] F) x)′ := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  simp only [Derivation.leibniz_div,smul_eq_mul,deriv_algebraMap,map_div₀,
    map_mul,map_sub,map_inv₀,map_pow,IsFractionRing.algEquivOfAlgEquiv_algebraMap,he]

theorem field_comparison (hs : B.system = C.system) :
    ∃ e : B.Extension ≃ₐ[K] C.Extension, ∀ x, e x′ = (e x)′ := by
  let Y := B.closed.unit
  let Z := C.closed.unit
  let A := B.system
  have hY : derivative Y.val = A.map (algebraMap K B.Extension) * Y.val := B.closed.equation
  have hZ : derivative Z.val = A.map (algebraMap K C.Extension) * Z.val := by
    dsimp [A]
    rw [hs]
    exact C.closed.equation
  let R := solutionRing (K := K) Y
  let S := solutionRing (K := K) Z
  let := ringDifferential A Y hY
  let := ringDifferential A Z hZ
  have : DifferentialAlgebra R B.Extension := ⟨fun _ => rfl⟩
  have : DifferentialAlgebra S C.Extension := ⟨fun _ => rfl⟩
  have : IsFractionRing R B.Extension := B.closed.fraction B.closed_generates
  have : IsFractionRing S C.Extension := C.closed.fraction C.closed_generates
  obtain ⟨e,he⟩ := exists_solutionRing_equiv (C := ℂ)
    (fun a ha => (B.closed.constants a).mp ha) (fun c => (B.closed.constants _).mpr ⟨c,rfl⟩)
    (fun a ha => (C.closed.constants a).mp ha) (fun c => (C.closed.constants _).mpr ⟨c,rfl⟩)
    A Y Z hY hZ
  exact ⟨IsFractionRing.algEquivOfAlgEquiv e,extend_differential e he⟩

omit [IsScalarTower ℂ K E] [IsScalarTower ℂ K F] [DifferentialAlgebra K E]
  [DifferentialAlgebra K F] in
private theorem frame_change (hs : B.system = C.system)
    (e : E ≃ₐ[K] F) (he : ∀ x, e x′ = (e x)′) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M ∧
      B.matrix.map e = C.matrix * M.map (algebraMap ℂ F) := by
  let Z := mapUnit e.toRingHom B.unit
  have hZ : derivative Z.val = C.system.map (algebraMap K F) * Z.val := by
    rw [mapUnit_val,derivative_map e.toRingHom (fun x => (he x).symm),B.equation,hs]
    change e.toRingHom.mapMatrix (_ * _) = _
    rw [map_mul]
    congr 1
    ext i j
    exact e.commutes _
  let T := C.unit⁻¹ * Z
  have ht : derivative T.val = 0 := transition_horizontal C.unit Z _ C.equation hZ
  have hz : Z.val = C.matrix * T.val := (C.unit.mul_inv_cancel_left Z.val).symm
  choose M hM using fun i j => (C.constants (T.val i j)).mp
    (show (T.val i j)′ = 0 from congrFun (congrFun ht i) j)
  let N : Matrix (Fin n) (Fin n) ℂ := M
  have hm : T.val = (algebraMap ℂ F).mapMatrix N := Matrix.ext hM
  refine ⟨N,?_,by rw [hm] at hz; exact hz⟩
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp T.isUnit
  rw [hm,← RingHom.map_det,isUnit_iff_ne_zero,map_ne_zero_iff _ (algebraMap ℂ F).injective] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)

omit [DifferentialAlgebra K E] [DifferentialAlgebra K F] in
private theorem intertwines (e : E ≃ₐ[K] F)
    (σ : automorphisms E) (τ : automorphisms F) (he : ∀ x, τ.val (e x) = e (σ.val x))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : B.matrix.map e = C.matrix * M.map (algebraMap ℂ F)) :
    M * B.actionMatrix σ = C.actionMatrix τ * M := by
  let f := e.toRingHom.mapMatrix (m := Fin n)
  let g := τ.val.toRingHom.mapMatrix (m := Fin n)
  let c := (algebraMap ℂ F).mapMatrix (m := Fin n)
  have he₁ : g (f B.matrix) = f (B.matrix.map σ.val) := Matrix.ext fun i j => he _
  have he₂ : f ((B.actionMatrix σ).map (algebraMap ℂ E)) = c (B.actionMatrix σ) := by
    ext i j
    change e (algebraMap ℂ E _) = algebraMap ℂ F _
    rw [IsScalarTower.algebraMap_apply ℂ K E,IsScalarTower.algebraMap_apply ℂ K F,e.commutes]
  have he₃ : g (c M) = c M := Matrix.ext fun _ _ => automorphism_constant _ _
  change f B.matrix = C.matrix * c M at hM
  have he₄ : g C.matrix = C.matrix * c (C.actionMatrix τ) := C.matrix_action τ
  rw [B.matrix_action,hM,map_mul,map_mul,he₂,he₃,he₄,hM,mul_assoc,mul_assoc] at he₁
  have hv : c (M * B.actionMatrix σ) = c (C.actionMatrix τ * M) := by
    rw [map_mul,map_mul]
    exact C.matrix_isUnit.mul_left_cancel he₁.symm
  exact Matrix.ext fun i j => (algebraMap ℂ F).injective (congrFun (congrFun hv i) j)

theorem compare_action (hs : B.system = C.system) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M ∧ ∀ τ : automorphisms C.Extension,
      ∃ σ : automorphisms B.Extension,
        M * B.closed.actionMatrix σ = C.closed.actionMatrix τ * M := by
  obtain ⟨e,he⟩ := B.field_comparison C hs
  obtain ⟨M,hu,hM⟩ := B.closed.frame_change C.closed hs e he
  refine ⟨M,hu,fun τ => ?_⟩
  let σ := (e.trans τ.val).trans e.symm
  have hσ (x : B.Extension) : τ.val (e x) = e (σ x) := (e.apply_symm_apply _).symm
  have hd : σ ∈ automorphisms B.Extension := by
    intro x
    apply e.injective
    rw [he,← hσ,← hσ,τ.property,he]
  exact ⟨⟨σ,hd⟩,B.closed.intertwines C.closed e _ τ hσ M hM⟩

/-- A variation exhibited on any local frame gives a variation in the
Galois image of the original solution field. -/
theorem transport_variation (hs : B.system = C.system) (h : RankOneVariation C.image) :
    RankOneVariation B.image := by
  obtain ⟨g,⟨τ,rfl⟩,hg,v,hv,hline⟩ := h
  obtain ⟨M,hu,hM⟩ := B.compare_action C hs
  obtain ⟨σ,hσ⟩ := hM τ
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have hp := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  have he (x : Fin n → ℂ) : M.mulVec (B.closed.linearAction σ x) =
      C.closed.linearAction τ (M.mulVec x) := by
    change M.mulVec ((B.closed.actionMatrix σ).mulVec x) =
      (C.closed.actionMatrix τ).mulVec (M.mulVec x)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hσ]
  obtain ⟨w,hw⟩ := hp v
  refine ⟨_,⟨σ,rfl⟩,?_,w,?_,?_⟩
  · intro hz
    apply hg
    ext x
    obtain ⟨x,rfl⟩ := hp x
    rw [← he,hz]
    rfl
  · rintro rfl
    exact hv (hw.symm.trans M.mulVec_zero)
  · intro x
    obtain ⟨a,ha⟩ := hline (M.mulVec x)
    refine ⟨a,hi ?_⟩
    rw [Matrix.mulVec_sub,he,ha,Matrix.mulVec_smul,hw]

end
end BinomialPowerSums.SeedGalois.Frame
