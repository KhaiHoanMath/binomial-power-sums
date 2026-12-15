import BinomialPowerSums.JetExtensionPull
import BinomialPowerSums.SeedGaloisHomogeneous

/-!
# Containing the two cubic Taylor columns

Each original cubic Taylor series is the realization of a vector in
the restored solution space. We place every derivative in its actual
solution field, and apply the two rank-two support theorems successively.
-/

namespace BinomialPowerSums.JetExtension

open FifthComplex SeedJordan SeedScalarProductRankContinuation SeedFactorialContinuation
  SeedGalois SeedJetCommon SeedScalarTaylorContinuation Companions
  SeedLowerImageContinuation SeedChainKernelContinuation TensorChains
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
attribute [local instance] FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 18000

local instance cubicSupportCharL : CharZero L := charZero_of_injective_algebraMap
  (algebraMap ℂ L).injective
local instance cubicSupportDiffL : Differential L := ⟨CompanionJets.laurentD⟩

private theorem frame_mem
    {F V : Type} [Field F] [Algebra K F] [Algebra ℂ F] [IsScalarTower ℂ K F]
    [Differential F] [DifferentialAlgebra K F] [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {u : ℕ → ℂ} {hm : ComplexSeed.Least u n} {hn : 0 < n}
    {b : Module.Basis (Fin n) ℂ V}
    {y : V →ₗ[ℂ] F} {hi : Function.Injective y}
    {hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ F c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K,
      (∑ i,R i • ComplexSeed.jet u i.val) = 0 →
      (∑ i,algebraMap K F (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (w : V) : y w ∈ (makeFrame hm hn b y hi hc he).field := by
  let B := makeFrame hm hn b y hi hc he
  rw [← b.sum_repr w,map_sum]
  apply B.field.sum_mem
  intro i _
  rw [map_smul,Algebra.smul_def,IsScalarTower.algebraMap_apply ℂ K F]
  apply B.field.mul_mem (B.field.algebraMap_mem _)
  have he' : B.u i (Pi.single ⟨0,hn⟩ 1) = y (b i) := functional_single _ _
  rw [← he']
  exact IntermediateField.subset_adjoin K _ ⟨(i,Pi.single ⟨0,hn⟩ 1),rfl⟩

abbrev cubic (d : ℕ) := CompanionJets.jet (ordinaryCompanion 3 0) d
abbrev dixon (d : ℕ) := CompanionJets.jet (alternatingCompanion 3 0) d

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance cubicSupportDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

abbrev cubicFrame : Frame 2 E := ordinaryFrame 3 (by decide)

theorem cubic_mem (d : ℕ) : laurent (cubic d) ∈ cubicFrame.field := by
  induction d with
  | zero =>
    have hm : seed 3 (1:ℂ) ∈ restoredProductSpace 3 :=
      ((ordinary_log_free_iff 2 _).mpr
        (Submodule.subset_span ⟨⟨0,by decide⟩,rfl⟩)).1
    have hv : SeedJordan.realize (seed 3 (1:ℂ)) ∈ cubicFrame.field := by
      unfold cubicFrame ordinaryFrame
      exact frame_mem (hm := ComplexSeed.ordinary_least 3 (by decide))
        (y := SeedJordan.realize.comp (restoredProductSpace 3).subtype) ⟨_,hm⟩
    rw [← SeedPropagation.Descent.ordinary_seed,realize_constant] at hv
    have he : cubic 0 = PrimeJet.emb (PowerSeries.mk (ComplexSeed.ordinarySeries 3)) := by
      change PrimeJet.emb (PowerSeries.mk fun n => (ordinaryCompanion 3 0 n : ℂ)) = _
      simp only [ordinaryCompanion_zero,Rat.cast_natCast]
    rw [he]
    exact hv
  | succ d ih =>
    change laurent (CompanionJets.jet _ (d+1)) ∈ _
    rw [← CompanionJets.laurentD_jet]
    change laurent (cubic d)′ ∈ _
    rw [laurent_diff]
    exact cubicFrame.derivative_mem _ ih

theorem Covered.ordinary {s : Set L}
    (h : Covered FifthCompanionField.field.val (laurent '' s)) :
    Covered FifthCompanionField.field.val (laurent '' (s ∪ Set.range cubic)) := by
  apply Covered.mono _ (h.plane _ _ ordinary_constants cubicFrame ordinary_cubic
    cubicFrame.field.val (fun _ => rfl))
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with hx|⟨d,rfl⟩
  · exact Or.inl ⟨x,hx,rfl⟩
  · exact Or.inr ⟨⟨_,cubic_mem d⟩,rfl⟩

private def ordinaryFifthInclusion : FifthCompanionField.Extension →+* E :=
  FifthCompanionField.field.val.toRingHom

private theorem transport {A B : Type} [Field A] [Field B] [Algebra K A] [Algebra K B]
    [Differential A] [Differential B]
    (f : FifthCompanionField.Extension →ₐ[K] A)
    (k : FifthCompanionField.Extension →ₐ[K] B)
    (m : L →ₐ[K] A) (n : L →ₐ[K] B) (g : A →+* B)
    (hg : ∀ x, g (algebraMap K A x) = algebraMap K B x)
    (hd : ∀ x, g x′ = (g x)′) (hk : ∀ x, g (f x) = k x) (hn : ∀ x, g (m x) = n x)
    (s : Set L) (h : Covered f (m '' s)) : Covered k (n '' s) := by
  let u : A →ₐ[K] B := {g with commutes' := hg}
  have hk' : u.comp f = k := AlgHom.ext hk
  have hn' : u '' (m '' s) = n '' s := by
    rw [Set.image_image]
    exact congrArg (fun t : L → B => t '' s) (funext hn)
  rw [← hk',← hn']
  exact h.map u hd

end

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

abbrev dixonFrame : Frame 2 E := alternatingFrame 3 (by decide)

def signedSeries : L →ₐ[K] E :=
  { signedLaurent.toRingHom with commutes' := fun _ => rfl }

theorem dixon_mem (d : ℕ) : signedSeries (dixon d) ∈ dixonFrame.field := by
  induction d with
  | zero =>
    have hm : seed 3 (-1:ℂ) ∈ restoredAlternatingProductSpace 3 :=
      ((alternating_log_free_iff 2 _).mpr
        (Submodule.subset_span ⟨⟨0,by decide⟩,rfl⟩)).1
    have hv : SeedJordan.realize (seed 3 (-1:ℂ)) ∈ dixonFrame.field := by
      unfold dixonFrame alternatingFrame
      exact frame_mem (hm := ComplexSeed.alternating_least 3 (by decide))
        (y := SeedJordan.realize.comp (restoredAlternatingProductSpace 3).subtype) ⟨_,hm⟩
    rw [← SeedPropagation.Descent.signed_seed] at hv
    have he : dixon 0 = PrimeJet.emb (PowerSeries.mk (ComplexSeed.alternatingSeries 3)) := by
      change PrimeJet.emb (PowerSeries.mk fun n => (alternatingCompanion 3 0 n : ℂ)) = _
      simp only [alternatingCompanion_zero,Rat.cast_intCast]
    rw [he]
    change signedLaurent (PrimeJet.emb _) ∈ _
    rw [signedLaurent_emb]
    exact hv
  | succ d ih =>
    change signedSeries (CompanionJets.jet _ (d+1)) ∈ _
    rw [← CompanionJets.laurentD_jet]
    change signedLaurent (CompanionJets.laurentD (dixon d)) ∈ _
    rw [← signedLaurent_derivative]
    exact dixonFrame.derivative_mem _ ih

theorem signed_constant (x : E) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c) := by
  obtain ⟨c,hc⟩ := signed_constants hx
  exact ⟨c,hc.trans (signedMap_constant c).symm⟩



theorem Covered.signed {f : FifthCompanionField.Extension →ₐ[K] E} {s : Set L}
    (h : Covered f (signedSeries '' s)) :
    Covered f (signedSeries '' (s ∪ Set.range dixon)) := by
  apply Covered.mono _ (h.plane _ _ signed_constant dixonFrame alternating_cubic
    dixonFrame.field.val (fun _ => rfl))
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with hx|⟨d,rfl⟩
  · exact Or.inl ⟨x,hx,rfl⟩
  · exact Or.inr ⟨⟨_,dixon_mem d⟩,rfl⟩

abbrev fifthSigned : FifthCompanionField.Extension →ₐ[K] E :=
  { pull.comp ordinaryFifthInclusion with
    commutes' := fun a => pull_coefficient (algebraMap K L a) }

end

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance transferDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem Covered.onCover {s : Set L}
    (h : Covered FifthCompanionField.field.val (laurent '' s)) :
    @Covered E _ signedAlgebra fifthSigned (signedSeries '' s) signedDifferential := by
  exact @transport E E _ _ logarithmAlgebra signedAlgebra _ signedDifferential
    FifthCompanionField.field.val fifthSigned laurent signedSeries pull
    (fun a => pull_coefficient (algebraMap K L a)) (fun x => (pull_deriv x).symm)
    (fun _ => rfl) pull_coefficient s h

end

end
end BinomialPowerSums.JetExtension
