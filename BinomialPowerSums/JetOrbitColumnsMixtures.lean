import BinomialPowerSums.JetOrbitColumnsDepth

/-!
# Ordered complex linear mixtures of the homogeneous companions

The preceding-field identity also works for an arbitrary linearly
independent list of Taylor solutions. The upper bounds survive any
choice of the list. In the classical image case each bound is exact.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit ComplexSeed
  SeedScalarTaylorContinuation SeedScalarProductRankContinuation SeedFactorialContinuation
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 8000

variable {m n r : ℕ}

def mixtureIndependent (p : Fin m → ℕ → ℂ) (i : Fin m) (d : ℕ) : Prop :=
  AlgebraicIndependent (CompanionJets.previous K (fun j => jet (p j)) Fin.val i)
    (fun a : Fin d => jet (p i) a.val)

def mixtureBounds (p : Fin m → ℕ → ℂ) (n r : ℕ) (image : Prop) : Prop :=
  ∀ i, (∀ d, mixtureIndependent p i d → d ≤ blockLength n r i.val) ∧
    (image → mixtureIndependent p i (blockLength n r i.val))

section General
variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

theorem makeFrame_mixture_bounds {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V}
    {y : V →ₗ[ℂ] E} {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (hb : GaloisProperties (makeFrame hm hn b y hi hc he) h χ)
    (hp : ∃ F, SeedPairing r (makeFrame hm hn b y hi hc he) F)
    (hs : Even r → 2 * m < n)
    (φ : L →ₐ[K] E) (hφ : ∀ a : L, (φ a)′ = φ (CompanionJets.laurentD a))
    (p : Fin m → ℕ → ℂ) (w : Fin m → V) (hw : LinearIndependent ℂ w)
    (h0 : ∀ i, y (w i) = φ (jet (p i) 0)) :
    mixtureBounds p n r (ClassicalImage r (makeFrame hm hn b y hi hc he)) := by
  let B := makeFrame hm hn b y hi hc he
  let v : Fin n → K := Pi.single ⟨0,hn⟩ 1
  let x := b.equivFun ∘ w
  have hx : LinearIndependent ℂ x :=
    hw.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
  have ho (i : Fin m) (u' : Fin n → K) : B.value u' (x i) = functional (y (w i)) u' :=
    makeFrame_observation (w i) u'
  have hv (i : Fin m) : B.value v (x i) = y (w i) := by
    rw [ho]
    exact functional_single (y (w i)) ⟨0,hn⟩
  have hd (i : Fin m) (a : ℕ) :
      Differential.deriv^[a] (y (w i)) = φ (jet (p i) a) := by
    induction a with
    | zero => exact h0 i
    | succ a ih =>
      rw [Function.iterate_succ_apply',ih,hφ]
      exact congrArg φ (deriv_jet (p i) a)
  let Y (i : Fin m) (a : ℕ) := φ (jet (p i) a)
  have hy (i : Fin m) (k : ℕ) : Differential.deriv^[k] (B.value v (x i)) = Y i k :=
    (congrArg (Differential.deriv^[k]) (hv i)).trans (hd i k)
  have hgen (i : Fin m) (u' : Fin n → K) :
      B.value u' (x i) = ∑ k, u' k • Y i k.val := by
    rw [ho]
    change (∑ j, u' j • Differential.deriv^[j.val] (y (w i))) = _
    simp only [hd,Y]
  intro i
  let W := columnSpan x i
  have hrank : finrank ℂ W = i.val := columnSpan_rank hx i
  have hne : B.value v (x i) ≠ 0 := by
    rw [hv]
    exact (map_ne_zero_iff _ hi).mpr (hw.ne_zero i)
  have heq := B.earlier_eq_previous x v Y hy hgen i
  have ht (d : ℕ) : mixtureIndependent p i d ↔ AlgebraicIndependent (B.earlier W)
      (fun a : Fin d => Differential.deriv^[a.val] (B.closed.value v (x i))) := by
    unfold mixtureIndependent W
    rw [← column_map_iff _ φ,← column_map_iff (B.earlier _) B.field.val,previous_map,heq]
    have he : (φ ∘ (fun a : Fin d => jet (p i) a.val)) =
        B.field.val ∘ (fun a : Fin d => Differential.deriv^[a.val] (B.closed.value v (x i))) :=
      funext fun a => ((B.closed_iterate v (x i) a.val).trans (hy i a.val)).symm
    rw [he]
  constructor
  · intro d hi
    obtain ⟨F,hF⟩ := hp
    have ha := hb.initial_bound hF hne W (B.earlier W)
      (fun z hz j => IntermediateField.subset_adjoin _ _ ⟨_,z,hz,rfl⟩)
      (fun he => by rw [hrank]; have := hs he; omega) ((ht d).mp hi)
    rwa [hrank] at ha
  · intro hg
    apply (ht _).mpr
    have ha := hb.classical_relative hg W (columnSpan_excludes hx i) hne
      (fun he => by rw [hrank]; have := hs he; omega)
    rwa [hrank] at ha

end General

private theorem list_bound (v : Fin n → ℕ → ℂ) (p : Fin m → ℕ → ℂ)
    (hp : LinearIndependent ℂ p)
    (hc : ∀ i, ∃ c : Fin n → ℂ, ∀ l, p i l = ∑ j, c j * v j l) : m ≤ n := by
  choose c h using hc
  let T := Fintype.linearCombination ℂ v
  have he : T ∘ c = p := by
    funext i l
    simp only [Function.comp_apply,T,Fintype.linearCombination_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (h i l).symm
  have hi : LinearIndependent ℂ c := LinearIndependent.of_comp T (he.symm ▸ hp)
  simpa using hi.fintype_card_le_finrank

open FifthComplex Companions
local instance mixtureCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance mixtureDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section Ordinary
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance mixtureDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_mixture_bounds (s : ℕ) (p : Fin m → ℕ → ℂ)
    (hp : LinearIndependent ℂ p)
    (hc : ∀ i, (CompanionJets.Label.ordinary s).taylorRow (p i)) :
    mixtureBounds p ((s+4)^2/8) (s+3) (CompanionJets.ordinaryClassical s) := by
  have hm := list_bound (fun j : Fin ((s+3+2)/4) => fun l =>
    (ordinaryCompanion (s+3) j.val l : ℂ)) p hp hc
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  let w : Fin m → restoredProductSpace (K:=ℂ) (s+3) :=
    fun i => ⟨constantSeries (p i),(ordinary_taylor_iff (s+2) _).mpr (hc i)⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (restoredProductSpace (s+3)).subtype
      (hp.map' constantSeries (LinearMap.ker_eq_bot.mpr constantSeries_injective))
  have hb := ordinary_galois (s+3) (by omega)
  have hf := ordinary_seed_pairing (s+3) (by omega)
  unfold ordinaryFrame at hb hf
  refine makeFrame_mixture_bounds hb hf
    (fun he => lt_of_le_of_lt (Nat.mul_le_mul_left 2 hm) (stable_columns _ (by omega) he))
    φ (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a) p w hw ?_
  intro i
  exact realize_constant (p i)

end Ordinary

section Alternating
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_mixture_bounds (s : ℕ) (p : Fin m → ℕ → ℂ)
    (hp : LinearIndependent ℂ p)
    (hc : ∀ i, (CompanionJets.Label.alternating s).taylorRow (p i)) :
    mixtureBounds p ((s+3)^2/4) (s+3) (CompanionJets.alternatingClassical s) := by
  have hm := list_bound (fun j : Fin ((s+3+2)/4) => fun l =>
    (alternatingCompanion (s+3) j.val l : ℂ)) p hp hc
  let φ : L →ₐ[K] E :=
    { signedLaurent.toRingHom with commutes' := fun _ => rfl }
  choose g hg _ ho ht using fun i =>
    (mem_alternatingTaylorDescent_iff _ _).mp ((alternating_taylor_iff (s+2) _).mpr (hc i))
  let w : Fin m → restoredAlternatingProductSpace (K:=ℂ) (s+3) := fun i => ⟨g i,hg i⟩
  have hw : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (restoredAlternatingProductSpace (s+3)).subtype
    apply LinearIndependent.of_comp evenPullback
    change LinearIndependent ℂ (evenPullback ∘ g)
    rw [show evenPullback ∘ g = constantSeries ∘ p from funext ht]
    exact hp.map' constantSeries (LinearMap.ker_eq_bot.mpr constantSeries_injective)
  have hb := alternating_galois (s+3) (by omega)
  have hf := alternating_seed_pairing (s+3) (by omega)
  unfold alternatingFrame at hb hf
  refine makeFrame_mixture_bounds hb hf
    (fun he => lt_of_le_of_lt (Nat.mul_le_mul_left 2 hm)
      (alternating_stable_columns _ (by omega) he))
    φ signedLaurent_derivative p w hw ?_
  intro i
  change realize (g i) = _
  rw [lift_signed_column _ _ (ho i) (ht i),show φ (jet (p i) 0) = _ from signedLaurent_emb _]
  rfl

end Alternating

theorem taylor_mixture_bounds (f : CompanionJets.Label) (p : Fin m → ℕ → ℂ)
    (hp : LinearIndependent ℂ p) (hc : ∀ i, f.taylorRow (p i)) :
    mixtureBounds p f.order f.exponent f.classicalImage := by
  cases f with
  | ordinary s => exact ordinary_mixture_bounds s p hp hc
  | alternating s => exact alternating_mixture_bounds s p hp hc

end
end BinomialPowerSums.SeedGalois
