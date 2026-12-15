import BinomialPowerSums.SeedJordanSplitting
import BinomialPowerSums.SeedJordanSummands
import BinomialPowerSums.SeedJordanCriterion

/-!
# An infinite family with irreducible unipotent action

For ordinary exponents of the form `4p−1` with `p` prime, the degree is
`2p²` and all local blocks are even. A proper summand stable under the
unipotent elements would have even dimension dividing `2p²`, hence at
most `2p`. The longest block has length `4p−2`, a contradiction.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}

private theorem variation_length {A : Matrix (Fin n) (Fin n) ℂ} (hr : 2 ≤ r)
    (ha : MatrixBlocks A (@ordinaryHeight r) (fun _ => 1)) :
    IsNilpotent (A.mulVecLin - 1 : End ℂ (Fin n → ℂ)) ∧
      (A.mulVecLin - 1 : End ℂ (Fin n → ℂ))^(r-2) ≠ 0 := by
  obtain ⟨w,hw⟩ := ha
  let N : End ℂ (Fin n → ℂ) := A.mulVecLin - 1
  have htop (j : Fin r) (k : ℕ) (hk : k < ordinaryHeight j) :
      (N^k) (w ⟨j,⟨k,hk⟩⟩) = w ⟨j,⟨0,by omega⟩⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : N (w ⟨j,⟨k+1,hk⟩⟩) = w ⟨j,⟨k,by omega⟩⟩ := by
        change A.mulVec _ - _ = _
        simp [hw]
      rw [pow_succ,End.mul_apply,he,ih]
  constructor
  · refine ⟨r,?_⟩
    apply w.ext
    rintro ⟨j,k,hk⟩
    have hlt : k < r := by unfold ordinaryHeight at hk; split at hk <;> omega
    have he : N (w ⟨j,⟨0,by omega⟩⟩) = 0 := by
      change A.mulVec _ - _ = 0
      simp [hw]
    change (N^r) (w ⟨j,⟨k,hk⟩⟩) = 0
    rw [show N^r = N^(r-(k+1)) * (N * N^k) by
      rw [← pow_succ',← pow_add,Nat.sub_add_cancel hlt],End.mul_apply,
      End.mul_apply,htop,he,map_zero]
  · intro he
    let j : Fin r := ⟨0,by omega⟩
    have hk : r-2 < ordinaryHeight j := by simp [ordinaryHeight,j]; omega
    have hw' := htop j (r-2) hk
    rw [show N^(r-2) = 0 from he] at hw'
    exact w.ne_zero _ hw'.symm

theorem GaloisProperties.ordinary_unipotents_of_divisors (hr : 2 ≤ r)
    (hb : GaloisProperties B (@ordinaryHeight r) (fun _ => 1))
    (hs : ∀ s : Finset (Fin r), let d := ∑ j ∈ s, ordinaryHeight j
      d ∣ n → d < n → d ≤ r-2) : UnipotentOrbit.Irreducible B.image := by
  by_contra hred
  obtain ⟨W,T,hw,ht,hc,hd,hl,hk⟩ := proper_summand _ hb.group_irreducible hred
  obtain ⟨σ,hσ⟩ := hb.local_element
  let u := B.closed.linearAction σ
  have hu : u ∈ B.image := ⟨σ,rfl⟩
  obtain ⟨hun,hne⟩ := variation_length hr hσ
  have hun' : Unipotent u := hun
  have hinj (i j : Fin r) (hi : 0 < ordinaryHeight i) (he : ordinaryHeight i = ordinaryHeight j) :
      i = j := by
    unfold ordinaryHeight at hi he
    apply Fin.ext
    split_ifs at hi he <;> omega
  obtain ⟨s,he⟩ := hσ.summand hinj hc (hw _ hu hun') (ht _ hu hun')
  rw [finrank_pi,Fintype.card_fin] at hd hl
  rw [he] at hd hl
  apply hne
  exact pow_eq_zero_of_le (he.le.trans (hs s hd hl)) (hk u hu hun')

open FifthComplex GaloisProperties
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance jordanPrimeCharZeroL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance jordanPrimeDifferentialL : Differential L := ⟨CompanionJets.laurentD⟩
local instance jordanPrimeDifferentialE : Differential FifthComplex.E :=
  ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_prime_unipotents (r : ℕ) (hr : 2 ≤ r) {p : ℕ} (hp : Nat.Prime p)
    (he : r+1 = 4*p) : UnipotentOrbit.Irreducible (ordinaryFrame r hr).image := by
  apply (ordinary_galois r hr).ordinary_unipotents_of_divisors hr
  intro s d hd hl
  have hn : (r+1)^2/8 = 2 * p^2 := by rw [he,mul_pow]; omega
  rw [hn] at hd hl
  have hev : 2 ∣ d := by
    apply Finset.dvd_sum
    intro j _
    unfold ordinaryHeight
    split <;> omega
  obtain ⟨k,hk⟩ := hev
  rw [hk] at hd hl ⊢
  obtain ⟨i,hi,hki⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide) hd)
  have hp2 := hp.two_le
  interval_cases i <;> simp only [hki,pow_zero,pow_one] at hl ⊢ <;> omega

theorem ordinary_prime_symplectic_iff (r : ℕ) (hr : 2 ≤ r) {p : ℕ} (hp : Nat.Prime p)
    (he : r+1 = 4*p) {F : LinearMap.BilinForm ℂ (Fin ((r+1)^2/8) → ℂ)} (hn : F ≠ 0) :
    FullIsometryGroup (ordinaryFrame r hr).image F ↔
      Preserves (ordinaryFrame r hr) F ∧ RankOneVariation (ordinaryFrame r hr).image := by
  have ho : Odd r := Nat.odd_iff.mpr (by omega)
  rw [ordinary_symplectic_iff r hr ho hn,and_iff_left (ordinary_prime_unipotents r hr hp he)]

end
end BinomialPowerSums.SeedGalois
