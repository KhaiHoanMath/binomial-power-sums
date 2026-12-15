import BinomialPowerSums.JetProductBaseChange
import BinomialPowerSums.JetProductNormalGenerators
import BinomialPowerSums.SeedBlocksTransport

/-!
# A homogeneous factor under a local embedding

The frame transported from the origin has exactly the image field
of the factor. A local rank-one element therefore restricts to a
normal generator of the original factor.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

variable {E : Type} [Field E] [Algebra K E] [Differential E]
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower

def Realizes (f : Label) (A : IntermediateField K E) : Prop :=
  ∀ (U : Type) [Field U] [Algebra K U] [Algebra ℂ U] [Differential U]
    [IsScalarTower ℂ K U] [DifferentialAlgebra K U],
    (∀ a : U, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ U c) →
    ∀ ρ : A →ₐ[K] U, (∀ x y : A, (x : E)′ = (y : E) → (ρ x)′ = ρ y) →
    ∃ C : Frame f.order U, C.D = SeedGalois.connection (SeedMixture.least f) ∧
      C.field = ρ.fieldRange ∧
      ∀ τ : automorphisms U, RankOneElement (C.linearAction τ) →
        ∃ g : A ≃ₐ[K] A, (∀ x, ρ (g x) = τ.val (ρ x)) ∧ Generates A g

section
variable {n : ℕ} {U : Type} [Field U] [Algebra K U] [Algebra ℂ U]
  [Differential U] [Algebra ℂ E]

private theorem field_image (B : Frame n E) (h : B.field = ⊤)
    (C : Frame n U) (ρ : E →ₐ[K] U) (he : ∀ i v, C.u i v = ρ (B.u i v)) :
    C.field = ρ.fieldRange := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,v⟩,rfl⟩
    exact ⟨_,(he i v).symm⟩
  rintro _ ⟨x,rfl⟩
  change ρ x ∈ C.field
  have hx : x ∈ B.field := by rw [h]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,v⟩,rfl⟩ := hx
    rw [← he]
    exact PeriodSubquotient.Connection.solutionField_value _ _ _
  | algebraMap a => rw [ρ.commutes]; exact C.field.algebraMap_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact C.field.add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact C.field.mul_mem hx hy
  | inv _ _ hx => rw [map_inv₀]; exact C.field.inv_mem hx

variable [IsScalarTower ℂ K E] [DifferentialAlgebra K E]

theorem realizes_frame (f : Label) {r : ℕ} {B : Frame f.order E}
    {h : Fin r → ℕ} {χ : Fin r → ℂ} (hb : GaloisProperties B h χ)
    (he : B.D = SeedGalois.connection (SeedMixture.least f))
    (hg : ClassicalImage r B) : Realizes f B.field := by
  intro V _ _ _ _ _ _ hc ρ hρ
  have hd (x : B.Extension) : ρ x′ = (ρ x)′ := (hρ x x′ rfl).symm
  obtain ⟨C,hC,hv⟩ := B.closed.transported ρ hd hc
  refine ⟨C,hC.trans he,field_image B.closed B.closed_generates C ρ hv,?_⟩
  intro τ ht
  obtain ⟨σ,hσ,hm⟩ := B.closed.restrict_transport ρ B.closed_generates hd C hv τ
  have hh : B.closed.linearAction σ = C.linearAction τ := by
    apply LinearEquiv.ext
    intro v
    change (B.closed.actionMatrix σ).mulVec v = (C.actionMatrix τ).mulVec v
    rw [hm]
  exact ⟨σ.val,hσ,hb.generates hg σ (hh.symm ▸ ht)⟩

end

theorem Realizes.map {F : Type} [Field F] [Algebra K F] [Differential F]
    {f : Label} {A : IntermediateField K E} (h : Realizes f A)
    (ψ : E →ₐ[K] F) (hψ : ∀ x, (ψ x)′ = ψ x′) : Realizes f (A.map ψ) := by
  intro U _ _ _ _ _ _ hc ρ hρ
  let e := A.equivMap ψ
  let u := ρ.comp e.toAlgHom
  have hd (x y : A) (he : (x : E)′ = (y : E)) : (u x)′ = u y :=
    hρ (e x) (e y) (by change (ψ (x : E))′ = ψ (y : E); rw [hψ,he])
  obtain ⟨C,hC,hf,ha⟩ := h U hc u hd
  refine ⟨C,hC,hf.trans ?_,?_⟩
  · ext s
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    exact ⟨x,rfl⟩
  intro τ ht
  obtain ⟨g,hg,hgen⟩ := ha τ ht
  refine ⟨(e.symm.trans g).trans e,?_,hgen.map ψ hψ g⟩
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  change u (g (e.symm (e x))) = τ.val (u x)
  rw [e.symm_apply_apply,hg]

end
end BinomialPowerSums.JetProduct

namespace BinomialPowerSums.JetProduct

open SeedGalois CompanionJets FifthComplex SeedJordan
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter signedAlgebra signedDifferential
  signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 12000


section
attribute [-instance] signedModule signedSMul signedAlgebra signedDifferential
  signedDifferentialAlgebra signedTower
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance localDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem transported_realization {U : Type} [Field U] [Algebra K U] [Differential U]
    (ψ : E →+* U) (hc : ∀ a, ψ (algebraMap K E a) = algebraMap K U a)
    (hd : ∀ x, (ψ x)′ = ψ x′) (s : ℕ) (hg : (Label.ordinary s).classicalImage) :
    Realizes (.ordinary s) (transported ψ hc s) := by
  let θ : E →ₐ[K] U := {ψ with commutes' := hc}
  exact Realizes.map (realizes_frame (.ordinary s) (ordinary_galois (s+3) (by omega)) rfl hg) θ hd

end

theorem realizes (f : Label) (hc : f.classicalImage) : Realizes f (factor f) := by
  cases f with
  | ordinary s =>
    exact transported_realization JetExtension.pull (fun a => JetExtension.pull_coefficient
      (algebraMap K L a)) JetExtension.pull_deriv s hc
  | alternating s =>
    exact realizes_frame (.alternating s) (alternating_galois (s+3) (by omega)) rfl hc

end
end BinomialPowerSums.JetProduct
