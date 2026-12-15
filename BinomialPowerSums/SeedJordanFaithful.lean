import BinomialPowerSums.SeedJordanSubgroups
import Mathlib.Algebra.Ring.Int.Units

/-!
# Faithful additive and signed local subgroups

Translations act faithfully when the longest logarithmic chain has
length at least two. The alternating deck involution is separately
detected by the odd chain starting at index one for every `r ≥ 4`.
This embeds the direct product of the additive group of ℂ with the
two signs into the alternating differential Galois group.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 5000

local instance seedJordanFaithfulCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanFaithfulDifferentialL : Differential L := ⟨CompanionJets.laurentD⟩

variable (r : ℕ) (hr : 2 ≤ r)

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance seedJordanFaithfulDifferentialE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinaryOrigin_injective (h3 : 3 ≤ r) :
    Function.Injective (ordinaryOrigin r hr) := by
  apply (injective_iff_map_eq_one _).mpr
  intro t ht
  by_contra h
  have ht' : t.toAdd ≠ 0 := fun he => h (Multiplicative.ext he)
  have he := ((ordinaryOrigin_blocks r hr ht').ordinary_square_index hr).2
  change ((((ordinaryFrame r hr).closed.actionMatrix (ordinaryOrigin r hr t))^2-1)^(r-2)) ≠ 0 at he
  rw [ht, Frame.actionMatrix_one, one_pow, sub_self, zero_pow (by omega : r-2 ≠ 0)] at he
  exact he rfl

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternatingOrigin_injective (h3 : 3 ≤ r) :
    Function.Injective (alternatingOrigin r hr) := by
  apply (injective_iff_map_eq_one _).mpr
  intro t ht
  by_contra h
  have ht' : t.toAdd ≠ 0 := fun he => h (Multiplicative.ext he)
  have he := ((alternatingOrigin_blocks r hr ht').alternating_square_index hr).2
  let B := alternatingFrame r hr
  change (((B.closed.actionMatrix (alternatingOrigin r hr t * alternatingDeck r hr))^2-1)^(r-2)) ≠ 0 at he
  rw [ht, one_mul, pow_two (B.closed.actionMatrix (alternatingDeck r hr)),
    ← Frame.actionMatrix_mul, ← pow_two (alternatingDeck r hr), alternatingDeck_square,
    Frame.actionMatrix_one, sub_self, zero_pow (by omega : r-2 ≠ 0)] at he
  exact he rfl

private theorem odd_obstruction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h4 : 4 ≤ r) (hA : MatrixBlocks A (@alternatingHeight r) (fun j => (-1 : ℂ)^j.val))
    (m : ℕ) : (A-1)^m ≠ 0 := by
  obtain ⟨w,hw⟩ := hA
  let j : Fin r := ⟨1,by omega⟩
  have hj : 0 < alternatingHeight j := by unfold alternatingHeight; dsimp [j]; omega
  let v := w ⟨j,⟨0,hj⟩⟩
  have he : A.mulVec v = -v := by
    simpa [v,j] using hw j ⟨0,hj⟩
  have hv (k : ℕ) : ((A-1)^k).mulVec v = (-2 : ℂ)^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : (A-1).mulVec v = (-2 : ℂ) • v := by
        rw [Matrix.sub_mulVec, he, Matrix.one_mulVec, neg_smul, two_smul]
        abel
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hs,
        smul_smul, pow_succ]
  intro hz
  have h := hv m
  rw [hz,Matrix.zero_mulVec] at h
  exact smul_ne_zero (pow_ne_zero _ (by norm_num : (-2 : ℂ) ≠ 0)) (w.ne_zero _) h.symm

theorem alternatingDeck_ne_one (h4 : 4 ≤ r) : alternatingDeck r hr ≠ 1 := by
  intro hd
  let B := alternatingFrame r hr
  have h₁ := alternatingOrigin_blocks r hr (c := 1) one_ne_zero
  have h₂ := alternatingOrigin_blocks r hr (c := 2) (by norm_num)
  rw [hd, mul_one] at h₁ h₂
  have he := (h₁.alternating_square_index hr).1
  rw [pow_two (B.closed.actionMatrix (alternatingOrigin r hr (Multiplicative.ofAdd 1))),
    ← Frame.actionMatrix_mul, ← map_mul,
    show Multiplicative.ofAdd (1:ℂ) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 2 from
      congrArg Multiplicative.ofAdd (show (1:ℂ) + 1 = 2 by norm_num)] at he
  exact odd_obstruction r h4 h₂ (r-1) he

/-- The sign factor on the generated alternating field. -/
def deckHom : ℤˣ →* automorphisms (alternatingFrame r hr).Extension where
  toFun u := if u = 1 then 1 else alternatingDeck r hr
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with (rfl|rfl) <;>
      rcases Int.units_eq_one_or v with (rfl|rfl) <;>
      simp [← pow_two, alternatingDeck_square]

/-- Both commuting factors at zero, acting on the full solution field. -/
def alternatingLocal : Multiplicative ℂ × ℤˣ →* automorphisms (alternatingFrame r hr).Extension where
  toFun p := alternatingOrigin r hr p.1 * deckHom r hr p.2
  map_one' := by simp
  map_mul' p q := by
    have hc : Commute (deckHom r hr p.2) (alternatingOrigin r hr q.1) := by
      change Commute (if p.2 = 1 then 1 else alternatingDeck r hr) _
      split
      · exact Commute.one_left _
      · exact alternatingDeck_commute _ _ _
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc, ← mul_assoc (alternatingOrigin r hr q.1), ← hc.eq]
    group

theorem alternatingLocal_injective (h4 : 4 ≤ r) :
    Function.Injective (alternatingLocal r hr) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨t,u⟩ he
  change alternatingOrigin r hr t * deckHom r hr u = 1 at he
  have hu : deckHom r hr u ^ 2 = 1 := by
    change (if u = 1 then 1 else alternatingDeck r hr) ^ 2 = 1
    split
    · simp
    · exact alternatingDeck_square _ _
  have ht : alternatingOrigin r hr t = deckHom r hr u := by
    apply mul_right_cancel (b := deckHom r hr u)
    rw [he,← pow_two,hu]
  have ht2 : t^2 = 1 := by
    apply alternatingOrigin_injective r hr (by omega)
    rw [map_pow,ht,hu,map_one]
  have ht' : t = 1 := by
    apply Multiplicative.ext
    rw [pow_two] at ht2
    have ha := congrArg Multiplicative.toAdd ht2
    change t.toAdd + t.toAdd = 0 at ha
    rw [← two_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by norm_num)
  rw [ht',map_one] at ht
  have hu' : u = 1 := by
    by_contra hn
    apply alternatingDeck_ne_one r hr h4
    exact (if_neg hn).symm.trans ht.symm
  exact Prod.ext ht' hu'

end Alternating
end
end BinomialPowerSums.SeedGalois
