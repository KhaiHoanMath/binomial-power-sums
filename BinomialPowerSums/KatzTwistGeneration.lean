import BinomialPowerSums.KatzTwistConstants
import BinomialPowerSums.KatzTwistCover

/-!
# Generation on the affine pieces of a projective closed immersion

A polynomial expression for a section is obtained by lifting it to the
affine open of projective space and then dehomogenizing. We work with
the actual K-algebra of the relative differential complex.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ProjectivePolynomialChart MvPolynomial HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {k σ : Type} [Field k]
variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of k)) (e : Y ⟶ projectiveSpace σ k)
    {s : Finset σ} {i : σ}

open SchemeForms

abbrev algebra (s : Finset σ) := (regularAlgebras p).obj (op (region e s))

def pull (hi : i ∈ s) : Coords k i →+* algebra p e s :=
  (e.appLE (standard k i) (region e s) (region_le e hi)).hom.comp (fromChart k i)

theorem pull_C (he : e ≫ structureMap σ k = p) (hi : i ∈ s) (a : k) :
    pull p e hi (C a) = algebraMap k (algebra p e s) a := by
  change e.appLE _ _ (region_le e hi) (fromChart k i (C a)) = scalar p (region e s) a
  rw [fromChart_C,← CommRingCat.comp_apply,scalar,Category.assoc,Scheme.Hom.appLE_comp_appLE]
  subst p
  rfl

theorem pull_X (hi : i ∈ s) (j : {j : σ // j ≠ i}) :
    pull p e hi (X j) = (ratio e hi j.val : algebra p e s) := by
  change e.appLE _ _ (region_le e hi) (fromChart k i (X j)) = _
  rw [fromChart_X]
  rfl

theorem appLE_surjective [IsClosedImmersion e] (i : σ) {V : Y.Opens} (h : V ≤ cover e i)
    (hv : V = cover e i) : Function.Surjective (e.appLE (standard k i) V h) := by
  subst V
  rw [← Scheme.Hom.app_eq_appLE]
  exact e.app_surjective _ (Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X k i) one_pos)

theorem pull_surjective [IsClosedImmersion e] (i : σ) :
    Function.Surjective (pull p e (Finset.mem_singleton_self i)) :=
  (appLE_surjective e i _ (region_singleton e i)).comp (fromChart_surjective _)

def algebraRatio (hi : i ∈ s) (j : σ) : algebra p e s := ratio e hi j

theorem generate_ratio [IsClosedImmersion e] (he : e ≫ structureMap σ k = p) (i : σ) :
    Algebra.adjoin k (Set.range (algebraRatio p e (Finset.mem_singleton_self i))) =
      ⊤ := by
  refine eq_top_iff.mpr fun y hy => ?_
  clear hy
  obtain ⟨f,rfl⟩ := pull_surjective p e i y
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [pull_C p e he]
    exact Subalgebra.algebraMap_mem _ _
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | mul_X f j hf =>
    rw [map_mul,pull_X]
    exact mul_mem hf (Algebra.subset_adjoin ⟨j.val,rfl⟩)

end
end BinomialPowerSums.KatzProjective
