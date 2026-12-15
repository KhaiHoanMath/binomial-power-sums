import BinomialPowerSums.JetProductIndices
import BinomialPowerSums.JetProductPrimitives

/-!
# Primitive coordinates on a single factor

In the coordinates of a fundamental matrix the high rows are
primitives. Their integrands belong to the homogeneous field and
are all negated by the same differential automorphism. We record
these properties so that they can be transported to a common cover.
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

/-- A differential automorphism, expressed without a separate choice of
a restricted differential structure on the subfield. -/
def Compatible (A : IntermediateField K E) (g : A ≃ₐ[K] A) :=
  ∀ x y : A, (x : E)′ = (y : E) → (g x : E)′ = (g y : E)

structure LocalData (f : Label) (φ : L →ₐ[K] E) (A : IntermediateField K E) : Prop where
  stable : ∀ x ∈ A, x′ ∈ A
  fixed : ∀ x : A, (∀ g, Compatible A g → g x = x) → ∃ a : K, algebraMap K A a = x
  low_mem : ∀ p, φ (low f p) ∈ A
  primitives : ∃ (y : High f → E) (a : High f → A) (g : A ≃ₐ[K] A),
    AlgebraicIndependent A y ∧
    (∀ p, y p ∈ Algebra.adjoin A (Set.range (φ ∘ high f))) ∧
    (∀ p, (y p)′ = (a p : E)) ∧ Compatible A g ∧ ∀ p, g (a p) = -a p

section
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
variable [Algebra ℂ E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  {n r : ℕ} {B : Frame n E} {h : Fin r → ℕ} {χ : Fin r → ℂ}

private theorem recover (B : Frame n E) (a : Fin n → E) (R : Subalgebra B.Extension E)
    (ha : ∀ i, B.expansion a (Pi.single i 1) ∈ R) (k : Fin n) : a k ∈ R := by
  let P := B.closed.unit
  let f := (algebraMap B.Extension E).mapMatrix (m:=Fin n)
  let b := (f P.val).mulVec a
  have hb (i) : b i ∈ R := by
    have he : b i = B.expansion a (Pi.single i 1) := by
      change (∑ j, B.u j (Pi.single i 1) * a j) = _
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact he.symm ▸ ha i
  have he : (f P.inv).mulVec b = a := by
    rw [show b = _ from rfl,Matrix.mulVec_mulVec,← map_mul,P.inv_val,map_one,Matrix.one_mulVec]
  rw [← he]
  change (∑ j, algebraMap B.Extension E (P.inv k j) * b j) ∈ R
  exact R.sum_mem fun j _ => R.mul_mem (R.algebraMap_mem _) (hb j)

private theorem negative_expansion (B : Frame n E) (hn : B.HasNegation) :
    ∃ g : B.Extension ≃ₐ[K] B.Extension, Compatible B.field g ∧
      ∀ a : Fin n → B.Extension,
        (∀ v, ∃ k : K, B.closed.expansion a v = algebraMap K B.Extension k) →
        ∀ i, g (a i) = -a i := by
  obtain ⟨σ,hσ⟩ := hn
  refine ⟨(σ⁻¹).val,fun x y he => ?_,fun a ha i => ?_⟩
  · have hxy : x′ = y := Subtype.ext he
    exact congrArg Subtype.val (((σ⁻¹).prop x).trans (congrArg (σ⁻¹).val hxy))
  have hm : B.closed.actionMatrix σ = -1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    change B.closed.linearAction σ (Pi.single j 1) = _
    rw [hσ,LinearEquiv.neg_apply,Matrix.neg_mulVec,Matrix.one_mulVec]
  rw [B.closed.expansion_action a σ ha,hm]
  simp [Matrix.one_apply,apply_ite,ite_mul]
end

section
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
variable [Algebra ℂ E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E]

open AffineRows

theorem of_frame (f : Label) {r : ℕ} {B : Frame f.order E}
    {h : Fin r → ℕ} {χ : Fin r → ℂ} (hb : GaloisProperties B h χ)
    (he : B.D = SeedGalois.connection (SeedMixture.least f))
    (φ : L →ₐ[K] E) (hφ : ∀ x, (φ x)′ = φ (laurentD x))
    (hg : ClassicalImage r B) : LocalData f φ B.field := by
  refine ⟨B.derivative_mem,?_,?_,?_⟩
  · exact fun x hx => (hb.fixed _).mp fun σ => hx σ.val fun u v hu =>
      congrArg Subtype.val ((σ.prop u).trans (congrArg σ.val (Subtype.ext hu)))
  · intro p
    apply low_mem f he φ hφ (taylorIndex f p.1) _ p.2.val
    change p.1.val < f.homogeneous
    rw [← taylor_count]
    exact p.1.isLt
  obtain ⟨y,hy,hi⟩ := hb.affine_expansion hg.variation (lifted f φ) (rational f he φ hφ)
    (nonsplitting f hb he φ hφ hg.negation)
  have hrat (j : highRows f) (w) : ∃ k : K,
      B.expansion (fun i => (y j i)′) w = algebraMap K E k := by
    rw [← Frame.expansion_derivative,hy,hy]
    exact rational f he φ hφ j w
  choose a ha hr using fun j => B.expansion_rational _ (hrat j)
  obtain ⟨g,hg',hn⟩ := negative_expansion B hg.negation
  refine ⟨fun p => y p.1 p.2,fun p => a p.1 p.2,g,hi,?_,fun p => ha p.1 p.2,
    hg',fun p => hn _ (hr p.1) p.2⟩
  intro p
  apply recover B (y p.1)
  intro i
  rw [hy]
  change φ (observation f p.1.val (Pi.single i 1)) ∈ _
  rw [observation_single]
  exact Algebra.subset_adjoin (Set.mem_range_self (f:=φ ∘ high f) (p.1,i))

end

end
end BinomialPowerSums.JetProduct
