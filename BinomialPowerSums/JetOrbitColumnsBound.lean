import BinomialPowerSums.JetOrbitColumnsBridge

/-!
# The first dependence of a column over the earlier columns

The upper bound requires a perfect preserved form of the prescribed
parity. The classical image hypothesis is used only to attain it.
Both directions concern the actual field of all earlier derivatives.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 8000

variable {m n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

/-- Parameterize a block by its actual Taylor coefficients and an
algebraic independence statement over the preceding jets. -/
def columnIndependent (p : Fin m → ℕ → ℚ) (i : Fin m) (d : ℕ) : Prop :=
  AlgebraicIndependent (CompanionJets.previous K (fun j => CompanionJets.jet (p j)) Fin.val i)
    (fun a : Fin d => CompanionJets.jet (p i) a.val)

def columnBounds (p : Fin m → ℕ → ℚ) (n r : ℕ) (image : Prop) : Prop :=
  ∀ i, (∀ d, columnIndependent p i d → d ≤ blockLength n r i.val) ∧
    (image → columnIndependent p i (blockLength n r i.val))

theorem GaloisProperties.column_bounds (hb : GaloisProperties B h χ)
    (hp : ∃ F, SeedPairing r B F) (hs : Even r → 2 * m < n)
    (v : Fin n → K) (x : Fin m → Fin n → ℂ) (hx : LinearIndependent ℂ x)
    (hne : ∀ i, B.value v (x i) ≠ 0)
    (φ : L →ₐ[K] E) (p : Fin m → ℕ → ℚ)
    (hv : ∀ i k, Differential.deriv^[k] (B.value v (x i)) = φ (CompanionJets.jet (p i) k))
    (hw : ∀ i u, B.value u (x i) = ∑ k, u k • φ (CompanionJets.jet (p i) k.val)) :
    columnBounds p n r (ClassicalImage r B) := by
  intro i
  let W := columnSpan x i
  have hrank : finrank ℂ W = i.val := columnSpan_rank hx i
  have heq := B.earlier_eq_previous x v _ hv hw i
  have ht (d : ℕ) : columnIndependent p i d ↔ AlgebraicIndependent (B.earlier W)
      (fun a : Fin d => Differential.deriv^[a.val] (B.closed.value v (x i))) := by
    unfold columnIndependent W
    rw [← column_map_iff _ φ,← column_map_iff (B.earlier _) B.field.val,previous_map,heq]
    have he : (φ ∘ (fun a : Fin d => CompanionJets.jet (p i) a.val)) =
        B.field.val ∘ (fun a : Fin d => Differential.deriv^[a.val] (B.closed.value v (x i))) :=
      funext fun a => ((B.closed_iterate v (x i) a.val).trans (hv i a.val)).symm
    rw [he]
  constructor
  · intro d hi
    obtain ⟨F,hF⟩ := hp
    have ha := hb.initial_bound hF (hne i) W (B.earlier W)
      (fun z hz j => IntermediateField.subset_adjoin _ _ ⟨_,z,hz,rfl⟩)
      (fun he => by rw [hrank]; have := hs he; omega) ((ht d).mp hi)
    rwa [hrank] at ha
  · intro hg
    apply (ht _).mpr
    have ha := hb.classical_relative hg W (columnSpan_excludes hx i) (hne i)
      (fun he => by rw [hrank]; have := hs he; omega)
    rwa [hrank] at ha

theorem makeFrame_column_bounds {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V}
    {y : V →ₗ[ℂ] E} {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (hb : GaloisProperties (makeFrame hm hn b y hi hc he) h χ)
    (hp : ∃ F, SeedPairing r (makeFrame hm hn b y hi hc he) F)
    (hs : Even r → 2 * m < n)
    (φ : L →ₐ[K] E) (hφ : ∀ a : L, (φ a)′ = φ (CompanionJets.laurentD a))
    (p : Fin m → ℕ → ℚ)
    (hval : AlgebraicIndependent K (fun i => CompanionJets.series (p i)))
    (hmem : ∀ i, ∃ w : V, y w = φ (CompanionJets.series (p i))) :
    columnBounds p n r (ClassicalImage r (makeFrame hm hn b y hi hc he)) := by
  choose w hw using hmem
  have hy : AlgebraicIndependent K (fun i => y (w i)) := by
    simp_rw [hw]
    exact hval.map' φ.injective
  have hl : LinearIndependent ℂ (fun i => y (w i)) :=
    (hy.restrictScalars (algebraMap ℂ K).injective).linearIndependent
  have hv : LinearIndependent ℂ w := LinearIndependent.of_comp y hl
  let x := b.equivFun ∘ w
  have hx : LinearIndependent ℂ x :=
    hv.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
  let v : Fin n → K := Pi.single ⟨0,hn⟩ 1
  let C := makeFrame hm hn b y hi hc he
  have ho (i : Fin m) (u' : Fin n → K) : C.value u' (x i) = functional (y (w i)) u' :=
    makeFrame_observation (w i) u'
  have h0 (i : Fin m) : C.value v (x i) = y (w i) := by
    rw [ho]
    exact functional_single (y (w i)) ⟨0,hn⟩
  have hd (i : Fin m) (a : ℕ) :
      Differential.deriv^[a] (y (w i)) = φ (CompanionJets.jet (p i) a) := by
    induction a with
    | zero => exact hw i
    | succ a ih =>
      rw [Function.iterate_succ_apply',ih,hφ]
      exact congrArg φ (deriv_jet (fun n => (p i n : ℂ)) a)
  refine hb.column_bounds hp hs v x hx (fun i => ?_) φ p (fun i k => ?_) (fun i u' => ?_)
  · rw [h0]
    exact hl.ne_zero i
  · rw [h0,hd]
  · rw [ho]
    change (∑ j, u' j • Differential.deriv^[j.val] (y (w i))) = _
    simp_rw [hd]

end
end BinomialPowerSums.SeedGalois
