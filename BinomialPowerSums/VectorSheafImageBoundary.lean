import BinomialPowerSums.ClosedStratumDirectImage
import BinomialPowerSums.HypercohomologyDelayMap

/-! # Connecting maps on the source and on the ambient space

The comparison for direct image intertwines connecting maps of
shifted-kernel sequences whenever the given sequence stays exact
after direct image. For closed embeddings this holds automatically.
-/

namespace BinomialPowerSums.VectorSheafImage
open CategoryTheory HypercohomologyExact UniversalExterior
open DerivedOpenDirectImage VectorSheafScalars
noncomputable section
universe u
variable (K : Type u) [Field K] {X Y : TopCat.{u}} (j : X ⟶ Y) (q : ℤ)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


/-- Naturality of the direct image comparison for a short exact sequence
whose termwise image is also exact. -/
theorem boundary_comparison {S : ShortComplex (CochainComplex (Sh K X) ℕ)}
    (hS : S.ShortExact) (hL : (S.map ((direct K j).mapHomologicalComplex (.up ℕ))).ShortExact)
    (e : (S.X₁.extend BoundaryCone.emb)⟦(1:ℤ)⟧ ≅ S.X₃.extend BoundaryCone.emb) :
    boundary (sections K Y) q hL (BoundaryCone.mappedShift (direct K j) e) ≫
        (hyperComparison K j q).app S.X₃ =
      (hyperComparison K j q).app S.X₃ ≫ boundary (sections K X) q hS e :=
  BoundaryCone.transport (direct K j) hS e (sections K X) q (sections K Y) q
    (comparison K j q) hL

variable {A U : CochainComplex (Sh K X) ℕ} {Z V : CochainComplex (Sh K Y) ℕ}
  {f : degreeDelay A ⟶ U} {g : U ⟶ A} {hfg : f ≫ g = 0}
  {i : degreeDelay Z ⟶ V} {p : V ⟶ Z} {hip : i ≫ p = 0}

/-- A map of exact sequences to the direct image intertwines the two
connecting endomorphisms if the map on shifted kernels agrees with the
map on quotients. -/
theorem delay_comparison
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hT : (ShortComplex.mk i p hip).ShortExact)
    (hL : ((ShortComplex.mk f g hfg).map ((direct K j).mapHomologicalComplex (.up ℕ))).ShortExact)
    (φ : ShortComplex.mk i p hip ⟶ (ShortComplex.mk f g hfg).map ((direct K j).mapHomologicalComplex (.up ℕ)))
    (h : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n) :
    let a := (hyperFunctor K Y q).map φ.τ₃ ≫ (hyperComparison K j q).app A
    boundary (sections K Y) q hT (shiftDelayIso Z) ≫ a =
      a ≫ boundary (sections K X) q hS (shiftDelayIso A) :=
  BoundaryCone.compare_delay (direct K j) (sections K X) q (sections K Y) q
    (comparison K j q) hS hT hL φ h

/-- For a closed embedding no condition on higher direct images is needed. -/
theorem closed_delay_comparison (hj : Topology.IsClosedEmbedding j)
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hT : (ShortComplex.mk i p hip).ShortExact)
    (φ : ShortComplex.mk i p hip ⟶ (ShortComplex.mk f g hfg).map ((direct K j).mapHomologicalComplex (.up ℕ)))
    (h : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n) :
    let a := (hyperFunctor K Y q).map φ.τ₃ ≫ (hyperComparison K j q).app A
    boundary (sections K Y) q hT (shiftDelayIso Z) ≫ a =
      a ≫ boundary (sections K X) q hS (shiftDelayIso A) :=
  delay_comparison K j q hS hT (ClosedForms.direct_shortExact j hj hS) φ h

end
end BinomialPowerSums.VectorSheafImage
