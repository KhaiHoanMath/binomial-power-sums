import BinomialPowerSums.JetAffineSeparation

/-!
# The high companions of a single label

The prescribed high derivatives are algebraically independent over
the field of *all* homogeneous companion derivatives if the homogeneous
image is classical. The proof applies to both origins, including the
quadratic descent of the signed equation.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

namespace AffineRows

variable (f : Label) {r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame f.order E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

local notation "W" => Fin f.order → K
variable (hb : GaloisProperties B h χ)
  (he : B.D = SeedGalois.connection (SeedMixture.least f))
  (φ : L →ₐ[K] E) (hφ : ∀ x, (φ x)′ = φ (laurentD x))

include he hφ in
theorem low_mem (j : Fin f.width) (hj : j.val < f.homogeneous) (k : ℕ) :
    φ (jet (f.companion j) k) ∈ B.field := by
  obtain ⟨ψ,hψ,hv⟩ := SeedMixture.low_horizontal f j hj
  let e := coordinates (SeedMixture.least f)
  let u := φ.toLinearMap.comp (ψ.comp e.toLinearMap)
  have hu : B.D.IsSolution u := by
    intro w
    change (φ (ψ (e w)))′ = φ (ψ (e (B.D.deriv w)))
    have hde : e (B.D.deriv w) = (SeedMixture.connection f).deriv (e w) := by
      rw [he]
      exact coords_derivative (SeedMixture.least f) w
    rw [hφ,hde,hψ]
    rfl
  obtain ⟨x,hx⟩ := B.solution_coordinates u hu
  have hm (v : SeedMixture.block f) : φ (ψ v) ∈ B.field := by
    obtain ⟨w,rfl⟩ := e.surjective v
    change u w ∈ B.field
    rw [hx,← B.closed_value]
    exact Subtype.prop _
  have ha (m : ℕ) : ψ (SeedMixture.vector f m) = jet (f.companion j) m := by
    induction m with
    | zero => exact hv
    | succ i ih => rw [← SeedMixture.step,hψ,ih,← laurentD_jet]; rfl
  rw [← ha]
  exact hm _

include he hφ in
theorem low_le : (lowField f).map φ ≤ B.field := by
  rw [lowField,IntermediateField.adjoin_map]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨_,⟨j,hj,k,rfl⟩,rfl⟩
  exact low_mem f he φ hφ j hj k

include hb he hφ in
theorem relative (hn : B.HasNegation) (hv : RankOneVariation B.image) :
    AlgebraicIndependent (lowField f)
      (fun p : highRows f × Fin f.order => jet (f.companion p.1.val) p.2.val) := by
  rw [independent_map_iff φ]
  let j := IntermediateField.inclusion (low_le f he φ hφ)
  exact AlgebraicIndependent.of_ringHom_of_comp_eq j (RingHom.id E)
    (full_relative f hb he φ hφ hn hv) j.injective rfl

end AffineRows

end
end BinomialPowerSums.SeedGalois

namespace BinomialPowerSums.CompanionJets

open SeedGalois FifthComplex SeedJordan
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 9000

local instance affineCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance affineDiffL : Differential L := ⟨laurentD⟩

section Ordinary
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance affineDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_high (s : ℕ) (hg : (Label.ordinary s).classicalImage) :
    let f := Label.ordinary s
    AlgebraicIndependent (lowField f)
      (fun p : highRows f × Fin f.order => jet (f.companion p.1.val) p.2.val) := by
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  have hi : ClassicalImage (s+3) (ordinaryFrame (s+3) (by omega)) := hg
  exact AffineRows.relative (.ordinary s) (ordinary_galois (s+3) (by omega)) rfl
    φ (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a) hi.negation hi.variation

end Ordinary

section Signed
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_high (s : ℕ) (hg : (Label.alternating s).classicalImage) :
    let f := Label.alternating s
    AlgebraicIndependent (lowField f)
      (fun p : highRows f × Fin f.order => jet (f.companion p.1.val) p.2.val) := by
  let φ : L →ₐ[K] E :=
    { signedLaurent.toRingHom with commutes' := fun _ => rfl }
  have hi : ClassicalImage (s+3) (alternatingFrame (s+3) (by omega)) := hg
  exact AffineRows.relative (.alternating s) (alternating_galois (s+3) (by omega)) rfl
    φ signedLaurent_derivative hi.negation hi.variation

end Signed

/-- All inhomogeneous rows contribute their full differential order
over the derivative field of every homogeneous companion. -/
theorem high_independent (f : Label) (hg : f.classicalImage) :
    AlgebraicIndependent (lowField f)
      (fun p : highRows f × Fin f.order => jet (f.companion p.1.val) p.2.val) := by
  cases f with
  | ordinary s => exact ordinary_high s hg
  | alternating s => exact alternating_high s hg

end
end BinomialPowerSums.CompanionJets
