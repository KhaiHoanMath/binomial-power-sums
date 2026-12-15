import BinomialPowerSums.SeedBlocksLog
import BinomialPowerSums.SeedBlocksUnramified
import BinomialPowerSums.SeedJordanSubgroups
import BinomialPowerSums.OrdinaryCriticalTaylor

/-!
# Irreducibility under the unipotents in every rank

A nontrivial system of unipotent summands gives a nonrational scalar
with finite orbit. The rank estimate for a permuted summand and the
Taylor solution hyperplanes give unramified germs away from zero.
The distinct chain lengths force invariance under the origin turn,
so no quadratic branch survives there either. Polynomial descent
and the Euler lattice at infinity now contradict nonrationality.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit ComplexSeed PascalRows
open FifthComplex QuarticJet.Frobenius
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 6000

local instance sbAllCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance sbAllDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section General
variable {n r m : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ} {u : ℕ → ℂ}
  {G : Type} [Field G] [Algebra K G] [Algebra ℂ G] [Differential G]
  [IsScalarTower ℂ K G] [DifferentialAlgebra K G] {B : Frame n G}

theorem GaloisProperties.unipotents_of_balanced (hb : GaloisProperties B h χ)
    (hm : Least u n) (he : B.D = connection hm) (hs : (moduleOf hm).Simple)
    (hn : 0 < n) (hy : ManyTaylor u n) (hbal : Balanced u)
    (hp : TopPower B.image m) (hpos : 0 < m)
    (hχ : ∀ j, χ j ^ 2 = 1)
    (hinj : ∀ i j, 0 < h i → h i = h j → i = j)
    (hz : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ → IsNilpotent (squareDelta A))
    (g : L →+* G) (hg : ∀ a, g a′ = (g a)′)
    (hfg : ∀ a : K, algebraMap K G a = g (algebraMap K L a))
    (horigin : ∀ y : B.Extension, IsAlgebraic K y →
      (∀ τ : automorphisms B.Extension, MatrixBlocks (B.closed.actionMatrix τ) h χ →
        τ.val y = y) → ∃ v : L, g v = y.val) :
    UnipotentOrbit.Irreducible B.image := by
  by_contra hred
  have hs' : B.D.Simple := by rw [he]; exact connection_simple hm hs
  obtain ⟨x,s,_,hx,_,_,_,_,horb,hfix⟩ := hb.finite_obstruction hs' hp hχ hinj hz hred
  exact hx (B.closed.orbit_of_unramified B.field.val.toRingHom g (fun _ => rfl) hg hfg
    B.closed_generates hm he hbal hn hy hpos (x := x) (s := s) horb
    (fun y hy => (hfix y hy).1) (fun y hy ha => horigin _ ha (hfix y hy).2))

end General

section Ordinary
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance sbAllDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- The unipotents of the ordinary seed image act irreducibly. -/
theorem ordinary_all_unipotents (r : ℕ) (hr : 3 ≤ r) :
    UnipotentOrbit.Irreducible (ordinaryFrame r (by omega)).image := by
  have hr' : 2 ≤ r := by omega
  have hb := ordinary_galois r hr'
  let i : Fin r := ⟨0,by omega⟩
  have hi : ordinaryHeight i = r-1 := by simp [ordinaryHeight,i]
  have hp := hb.topPower (fun _ => one_pow _) i (by rw [hi]; omega) (by
    intro j hj
    have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
    rw [hi,ordinaryHeight]
    split <;> omega)
  rw [hi,show r-1-1=r-2 by omega] at hp
  refine hb.unipotents_of_balanced (ordinary_least r hr') rfl (ordinary_simple r hr')
    (Nat.div_pos (by nlinarith) (by decide)) (ordinary_manyTaylor r hr') (ordinary_balanced r hr')
    hp (by omega) (fun _ => one_pow _) ?_ ?_ coefficient
      (fun a => (FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a).symm) (fun _ => rfl) ?_
  · intro j k hj hk
    unfold ordinaryHeight at hj hk
    apply Fin.ext
    split_ifs at hj hk <;> omega
  · intro A hA
    exact ⟨r-1,by rw [squareDelta,← map_pow,(hA.ordinary_square_index hr').1,map_zero]⟩
  · intro y hy _
    exact algebraic_laurent (ordinaryFrame r hr').field.val.toRingHom (algebraMap K L)
      (fun _ => rfl) hy

end Ordinary

section Alternating
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_origin_descent (r : ℕ) (hr : 2 ≤ r)
    (x : (alternatingFrame r hr).Extension) (hx : IsAlgebraic K x)
    (hfix : ∀ τ : automorphisms (alternatingFrame r hr).Extension,
      MatrixBlocks ((alternatingFrame r hr).closed.actionMatrix τ) (@alternatingHeight r)
        (fun j => (-1:ℂ)^j.val) → τ.val x = x) :
    ∃ v : L, signedLaurent v = x.val := by
  obtain ⟨y,hy⟩ := algebraic_laurent (alternatingFrame r hr).field.val.toRingHom
    (signedPull.comp (algebraMap K L)) (fun _ => rfl) hx
  change coefficient y = x.val at hy
  let τ := alternatingOrigin r hr (Multiplicative.ofAdd 1) * alternatingDeck r hr
  have hf := congrArg Subtype.val (hfix τ (alternatingOrigin_blocks r hr one_ne_zero))
  change translation 1 (deckLift x.val) = x.val at hf
  rw [← hy,deckLift_coefficient,translation_coefficient] at hf
  obtain ⟨v,hv⟩ := signedPull_of_deck (coefficient.injective hf)
  exact ⟨v,by rw [signedLaurent_apply,hv,hy]⟩

/-- The unipotents of the alternating seed image act irreducibly. -/
theorem alternating_all_unipotents (r : ℕ) (hr : 3 ≤ r) :
    UnipotentOrbit.Irreducible (alternatingFrame r (by omega)).image := by
  have hr' : 2 ≤ r := by omega
  have hb := alternating_galois r hr'
  have hχ (j : Fin r) : ((-1:ℂ)^j.val)^2 = 1 := by
    rw [← pow_mul,mul_comm j.val,pow_mul,neg_one_sq,one_pow]
  let i : Fin r := ⟨0,by omega⟩
  have hi : alternatingHeight i = r-1 := by simp [alternatingHeight,i]
  have hp := hb.topPower hχ i (by rw [hi]; omega) (by
    intro j hj
    have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
    rw [hi,alternatingHeight]
    omega)
  rw [hi,show r-1-1=r-2 by omega] at hp
  refine hb.unipotents_of_balanced (alternating_least r hr') rfl (alternating_simple r hr')
    (Nat.div_pos (by nlinarith) (by decide)) (alternating_manyTaylor r hr')
    (alternating_balanced r hr') hp (by omega) hχ ?_ ?_ signedLaurent.toRingHom
      (fun a => (signedLaurent_derivative a).symm) (fun _ => rfl)
      (alternating_origin_descent r hr')
  · intro j k hj hk
    unfold alternatingHeight at hj hk
    exact Fin.ext (by omega)
  · intro A hA
    exact ⟨r-1,by rw [squareDelta,← map_pow,(hA.alternating_square_index hr').1,map_zero]⟩

end Alternating
end
end BinomialPowerSums.SeedGalois
