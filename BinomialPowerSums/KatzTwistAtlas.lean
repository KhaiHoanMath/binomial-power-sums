import BinomialPowerSums.KatzTwistGeneration
import BinomialPowerSums.KatzOrderAtlas

/-!
# Projective atlas from a genuine closed immersion

This construction uses the K-algebras of regular functions on all the
intersections of the pulled-back standard cover. The parameter V allows
extensionally equal presentations, e.g. intersections with the top open
appearing in global sections of the Čech resolution.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ProjectivePolynomialChart SchemeForms
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

local notation "K" => RatFunc ℚ

variable {σ : Type} [Fintype σ] [LinearOrder σ]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K)

variable (V : Finset σ → Y.Opens) (hV : ∀ s, V s = region e s)

omit [Fintype σ] [LinearOrder σ] in
include hV in
theorem anti_for {s t : Finset σ} (h : s ⊆ t) : V t ≤ V s :=
  (hV t).le.trans ((region_anti e h).trans (hV s).ge)

def coordFor (hV : ∀ s, V s = region e s) (s : Finset σ) (i : σ) (hi : i ∈ s) (j : σ) :
    (regularAlgebras p).obj (op (V s)) :=
  e.appLE (standard K i) (V s) ((hV s).le.trans (region_le e hi)) (coord K i j)

def atlasFor [IsClosedImmersion e] (he : e ≫ structureMap σ K = p)
    (V : Finset σ → Y.Opens) (hV : ∀ s, V s = region e s) :
    KatzOrder.ProjectiveAtlas σ where
  A s := (regularAlgebras p).obj (op (V s))
  res h := ((regularAlgebras p).map (homOfLE (anti_for e V hV h)).op).hom
  refl s := by
    exact congrArg CommAlgCat.Hom.hom ((regularAlgebras p).map_id (op (V s)))
  trans h h' := by
    exact congrArg CommAlgCat.Hom.hom ((regularAlgebras p).map_comp
      (homOfLE (anti_for e V hV h)).op (homOfLE (anti_for e V hV h')).op).symm
  X := coordFor p e V hV

  self hi := by
    have h := funext hV
    subst V
    exact ratio_self e hi
  mul hi hj l := by
    have h := funext hV
    subst V
    exact ratio_mul e hi hj l
  natural {s t} h {i} hi j := by
    have h' := funext hV
    subst V
    exact ratio_natural e h hi j
  generate i := by
    have h := funext hV
    subst V
    exact generate_ratio p e he i
  away hi j := by
    have h := funext hV
    subst V
    exact away_ratio e hi j

/-- The atlas on the standard coordinate intersections. -/
def atlas [IsClosedImmersion e] (he : e ≫ structureMap σ K = p) : KatzOrder.ProjectiveAtlas σ :=
  atlasFor p e he (region e) (fun _ => rfl)

/-- The atlas on the opens appearing in global sections of Čech cochains. -/
def topAtlas [IsClosedImmersion e] (he : e ≫ structureMap σ K = p) : KatzOrder.ProjectiveAtlas σ :=
  atlasFor p e he (fun s => ⊤ ⊓ region e s) (fun _ => top_inf_eq _)

end
end BinomialPowerSums.KatzProjective
