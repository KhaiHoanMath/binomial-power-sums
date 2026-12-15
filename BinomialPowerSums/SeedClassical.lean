import BinomialPowerSums.OrthogonalGalois
import BinomialPowerSums.OrthogonalGenerators
import BinomialPowerSums.SeedDualInvariant
import BinomialPowerSums.SeedJordanPrime
import BinomialPowerSums.SeedJordanTwicePrime
import BinomialPowerSums.SeedConifoldDeck
import BinomialPowerSums.SeedConifoldFifth

/-!
# The classical groups of the seed equations

Both representations admit a nondegenerate invariant form with sign
(-1)^r over the original base. If the unipotents act irreducibly, fullness
is equivalent to one variation of rank one. The alternating quartic
requires no extra input, since the deck involution gives the variation.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Abstract
variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open OrthogonalClosure OrthogonalClosure.Specialization

open GaloisProperties
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 6000

/-- A nondegenerate invariant pairing of the prescribed parity. -/
structure SeedPairing (r : ℕ) (B : Frame n E)
    (F : LinearMap.BilinForm ℂ (Fin n → ℂ)) : Prop where
  nonzero : F ≠ 0
  preserves : Preserves B F
  perfect : F.Nondegenerate
  parity : ∀ x y, F y x = (-1 : ℂ)^r * F x y

/-- Equality with the full isometry group in the solution representation. -/
def ClassicalImage (r : ℕ) (B : Frame n E) : Prop :=
  ∃ F, SeedPairing r B F ∧ FullIsometryGroup B.image F

theorem SeedPairing.symmetric {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
    (hf : SeedPairing r B F) (he : Even r) : F.IsSymm :=
  ⟨fun x y => by rw [hf.parity y x,he.neg_one_pow,one_mul]⟩

theorem SeedPairing.alternating {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}
    (hf : SeedPairing r B F) (ho : Odd r) : F.IsAlt :=
  alt_of_odd ho hf.parity

theorem ClassicalImage.variation (hi : ClassicalImage r B) : RankOneVariation B.image := by
  obtain ⟨F,hf,hg⟩ := hi
  rcases Nat.even_or_odd r with he|ho
  · exact hg.symmetric_variation hf.nonzero (hf.symmetric he)
  · exact hg.variation hf.nonzero (hf.alternating ho)

theorem GaloisProperties.classical_iff (hb : GaloisProperties B h χ)
    (hp : ∃ F, SeedPairing r B F) (hir : UnipotentOrbit.Irreducible B.image) :
    ClassicalImage r B ↔ RankOneVariation B.image := by
  obtain ⟨F,hf⟩ := hp
  exact ⟨ClassicalImage.variation,fun hv =>
    ⟨F,hf,(hb.full_iff_variation hir hf.preserves hf.nonzero hf.parity).mpr hv⟩⟩

theorem GaloisProperties.unipotents_of_mixed (hb : GaloisProperties B h χ)
    (hr : 3 ≤ r) (hm : MixedIrreducible B.image)
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ →
        (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0) : UnipotentOrbit.Irreducible B.image := by
  obtain ⟨σ,hσ⟩ := hb.local_element
  obtain ⟨hz,hne⟩ := hs _ hσ
  let u := B.closed.linearAction (σ^2)
  have he : (u.toLinearMap - 1 : End ℂ (Fin n → ℂ)) =
      Matrix.toLinAlgEquiv' (B.closed.actionMatrix σ ^ 2 - 1) := by
    rw [map_sub,map_one]
    congr 1
    change Matrix.toLinAlgEquiv' (B.closed.actionMatrix (σ^2)) = _
    rw [pow_two,B.closed.actionMatrix_mul,pow_two]
  have hu : Unipotent u := ⟨r-1,by rw [he,← map_pow,hz,map_zero]⟩
  refine of_mixed _ hm ⟨σ^2,rfl⟩ hu ?_
  intro h1
  change u = 1 at h1
  have ht : (u.toLinearMap - 1 : End ℂ (Fin n → ℂ)) = 0 := by rw [h1]; exact sub_self _
  rw [he] at ht
  exact hne (pow_eq_zero_of_le (show 1 ≤ r-2 by omega)
    (by rw [pow_one]; exact Matrix.toLinAlgEquiv'.injective (ht.trans (map_zero _).symm)))

end Abstract

open FifthComplex
local instance classicalCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance classicalDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance classicalDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

variable (r : ℕ) (hr : 2 ≤ r)

theorem ordinary_seed_pairing : ∃ F, SeedPairing r (ordinaryFrame r hr) F := by
  obtain ⟨F,hn,hf⟩ := SeedDual.ordinary_invariant r hr
  obtain ⟨hd,hs⟩ := (ordinary_galois r hr).ordinary_symmetry hr hf hn
  exact ⟨F,hn,hf,hd,hs⟩

theorem ordinary_image_iff (hir : UnipotentOrbit.Irreducible (ordinaryFrame r hr).image) :
    ClassicalImage r (ordinaryFrame r hr) ↔ RankOneVariation (ordinaryFrame r hr).image :=
  (ordinary_galois r hr).classical_iff (ordinary_seed_pairing r hr) hir

theorem ordinary_image_iff_mixed (hl : 3 ≤ r) (hm : MixedIrreducible (ordinaryFrame r hr).image) :
    ClassicalImage r (ordinaryFrame r hr) ↔ RankOneVariation (ordinaryFrame r hr).image :=
  ordinary_image_iff r hr ((ordinary_galois r hr).unipotents_of_mixed hl hm
    (fun _ h => h.ordinary_square_index hr))

theorem ordinary_image_iff_small (hle : r ≤ 12) :
    ClassicalImage r (ordinaryFrame r hr) ↔ RankOneVariation (ordinaryFrame r hr).image := by
  have hs : (r+1)^2/8/2 ≤ r-2 := by interval_cases r <;> decide
  exact ordinary_image_iff r hr ((ordinary_galois r hr).ordinary_unipotents hr hs)

theorem ordinary_image_iff_prime {p : ℕ} (hp : Nat.Prime p)
    (he : r+1 = 4*p) :
    ClassicalImage r (ordinaryFrame r hr) ↔ RankOneVariation (ordinaryFrame r hr).image :=
  ordinary_image_iff r hr (ordinary_prime_unipotents r hr hp he)

theorem ordinary_five_image : ClassicalImage 5 (ordinaryFrame 5 (by decide)) :=
  (ordinary_image_iff_small 5 (by decide) (by decide)).mpr ordinary_five_variation

end

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

variable (r : ℕ) (hr : 2 ≤ r)

theorem alternating_seed_pairing : ∃ F, SeedPairing r (alternatingFrame r hr) F := by
  obtain ⟨F,hn,hf⟩ := SeedDual.alternating_invariant r hr
  obtain ⟨hd,hs⟩ := (alternating_galois r hr).alternating_symmetry hr hf hn
  exact ⟨F,hn,hf,hd,hs⟩

theorem alternating_image_iff (hir : UnipotentOrbit.Irreducible (alternatingFrame r hr).image) :
    ClassicalImage r (alternatingFrame r hr) ↔ RankOneVariation (alternatingFrame r hr).image :=
  (alternating_galois r hr).classical_iff (alternating_seed_pairing r hr) hir

theorem alternating_image_iff_mixed (hl : 3 ≤ r) (hm : MixedIrreducible (alternatingFrame r hr).image) :
    ClassicalImage r (alternatingFrame r hr) ↔ RankOneVariation (alternatingFrame r hr).image :=
  alternating_image_iff r hr ((alternating_galois r hr).unipotents_of_mixed hl hm
    (fun _ h => h.alternating_square_index hr))

theorem alternating_image_iff_small (hle : r ≤ 6) :
    ClassicalImage r (alternatingFrame r hr) ↔ RankOneVariation (alternatingFrame r hr).image := by
  have hs : r^2/4/2 ≤ r-2 := by interval_cases r <;> decide
  exact alternating_image_iff r hr ((alternating_galois r hr).alternating_unipotents hr hs)

theorem alternating_image_iff_prime {p : ℕ} (hp : Nat.Prime p)
    (he : r = 2*p) :
    ClassicalImage r (alternatingFrame r hr) ↔ RankOneVariation (alternatingFrame r hr).image :=
  alternating_image_iff r hr (alternating_prime_unipotents r hr hp he)

theorem alternating_four_image : ClassicalImage 4 (alternatingFrame 4 (by decide)) :=
  (alternating_image_iff_small 4 (by decide) (by decide)).mpr alternating_four_variation

end

end
end BinomialPowerSums.SeedGalois
