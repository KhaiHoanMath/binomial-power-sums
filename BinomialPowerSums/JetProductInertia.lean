import BinomialPowerSums.JetProductPlace
import BinomialPowerSums.JetProductNormalPV
import BinomialPowerSums.JetProductPV

/-!
# Separating the factors by their dominant singularities

Localize the compositum at each positive radius, including radii of
nonmaximal labels. The induced global automorphism fixes every smaller
factor and acts on the chosen one by a normal generator. There is no
condition on its action on larger factors.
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
variable [DifferentialAlgebra K E]
  {I : Type} [Finite I] {F : I → IntermediateField K E} {f : I → Label}

open LucasRelations
attribute [local instance] locationJetDiffL
attribute [local instance 2500] locationJetModL
attribute [local instance 2501] locationJetSmulL

local notation "M" => join F univ

theorem local_inertia (hf : ∀ i, PV (F i))
    (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))
    (hR : ∀ i, Realizes (f i) (F i)) (i : I) :
    ∃ (g : M ≃ₐ[K] M) (σ : F i ≃ₐ[K] F i),
      Compatible (M) g ∧ (∀ x, g (inc F i x) = inc F i (σ x)) ∧
      (∀ j, (f j).spectralTop < (f i).spectralTop → ∀ x, g (inc F j x) = inc F j x) ∧
      Generates (F i) σ := by
  obtain ⟨d,_,hgen,hval⟩ := (PV.join hf).realize
  have hm (x : M) (hx : x′ = 0) : ∃ c : ℂ, x = algebraMap K (M) (algebraMap ℂ K c) := by
    obtain ⟨c,he⟩ := hc ((M).val x) (by rw [← hval,hx,map_zero])
    exact ⟨c,Subtype.ext he⟩
  let z : ℂ := seedRadius (f i)
  have hz : z ≠ 0 := by
    rw [show z = (seedRadius (f i) : ℂ) from rfl,Label.seedRadius_eq,Complex.ofReal_inv]
    exact (f i).spectralPoint_ne_zero
  let _ : Algebra K L := (place z).toAlgebra
  have : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun c => (place_const z c).symm
  have : DifferentialAlgebra K L := ⟨place_deriv z⟩
  obtain ⟨V,_,_,_,_,_,_,_,_,_,_,φ,hd,hcv,hfix,hres⟩ := local_model L laurent_constants hgen hm
  have hp (a : K) : algebraMap K V a = algebraMap L V (place z a) :=
    IsScalarTower.algebraMap_apply K L V a
  let ρ (j : I) := φ.comp (inc F j)
  have hρ (j : I) (x y : F j) (he : (x : E)′ = (y : E)) : (ρ j x)′ = ρ j y := by
    change (φ (inc F j x))′ = φ (inc F j y)
    rw [← hd]
    exact congrArg φ (Subtype.ext ((hval _).trans he))
  obtain ⟨C,hC,_,ha⟩ := hR i V hcv (ρ i) (hρ i)
  obtain ⟨τ,hτ,hmove⟩ := movement hp C (nonsplit_at_radius (f i) C hC) hfix
  let t : automorphisms V := ⟨τ.restrictScalars K,hτ⟩
  have ht (a : L) : t.val (algebraMap L V a) = algebraMap L V a := τ.commutes a
  obtain ⟨σ,hσ,hg⟩ := ha t (C.rank_one_at_place (f i) hC hz hp t ht hmove)
  obtain ⟨g,he⟩ := hres τ hτ
  refine ⟨g.val,σ,?_,?_,?_,hg⟩
  · intro x y hy
    have hxy : x′ = y := (M).val.injective ((hval x).trans hy)
    exact (hval (g.val x)).symm.trans (congrArg (M).val
      ((g.prop x).trans (congrArg g.val hxy)))
  · intro x
    exact φ.injective ((he _).trans (hσ x).symm)
  · intro j hj x
    obtain ⟨B,hB,hfield,_⟩ := hR j V hcv (ρ j) (hρ j)
    apply φ.injective
    refine (he _).trans (fixed_field hp B (B.split_at_larger_radius hB hj) t ht _ ?_)
    rw [hfield]
    exact ⟨x,rfl⟩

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

open Set

theorem supported (t : Set Label) [Finite t] (hc : ∀ i : t, i.val.classicalImage) :
    Supported t := by
  have he (x : E) (hx : x′ = 0) : ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c) := by
    obtain ⟨c,h⟩ := (constants x).mp hx
    exact ⟨c,h.trans (IsScalarTower.algebraMap_apply ℂ K E c)⟩
  have hp : ∀ i, PV (family t i) := fun i => PV.factor i.val
  exact PV.independentActions hp he (fun i : t => i.val.spectralTop)
    (Label.spectralTop_injective.comp Subtype.val_injective)
    (local_inertia (f:=fun i : t => i.val) hp he (fun i => realizes i.val (hc i)))

end
end BinomialPowerSums.JetProduct
