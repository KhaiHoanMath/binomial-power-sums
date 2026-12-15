import BinomialPowerSums.SeedJordanFaithful
import BinomialPowerSums.SeedJordanReflection

/-!
# The alternating deck involution on individual Jordan chains

The sign and the logarithmic translation commute. The translation
is unipotent, so the sign acts by the eigenvalue of the half-turn on
each whole Jordan chain. At exponent four a single vector has sign
minus, giving an actual rank-one variation in the Galois group.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan FifthComplex
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000

section
variable {r n : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {T D : Matrix (Fin n) (Fin n) ℂ}

private theorem no_negative {v : Fin n → ℂ} {m : ℕ}
    (ht : (T-1)^m = 0) (hv : T.mulVec v = -v) : v = 0 := by
  have ht' : (T-1).mulVec v = (-2 : ℂ) • v := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,hv,neg_smul,two_smul]
    abel
  have he (k : ℕ) : ((T-1)^k).mulVec v = (-2 : ℂ)^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,ht',smul_smul,pow_succ]
  have hm := he m
  rw [ht,Matrix.zero_mulVec] at hm
  exact (smul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by norm_num))

theorem sign_blocks (hb : MatrixBlocks (T*D) h χ) (he : ∀ j, χ j ^ 2 = 1)
    (hd : D^2 = 1) (hc : D*T = T*D) {m : ℕ} (ht : (T-1)^m = 0) :
    ∃ w : Basis (Index h) ℂ (Fin n → ℂ), ∀ (j : Fin r) (k : Fin (h j)),
      D.mulVec (w ⟨j,k⟩) = χ j • w ⟨j,k⟩ := by
  obtain ⟨w,hw⟩ := hb
  refine ⟨w,fun j k => ?_⟩
  let A := T*D
  have comm : A*D = D*A := by dsimp [A]; rw [← mul_assoc D T,hc]
  have hda : D*A = T := by
    dsimp [A]; rw [← mul_assoc,hc,mul_assoc,← pow_two,hd,mul_one]
  have step (x p : Fin n → ℂ) (hx : A.mulVec x = χ j • x + p)
      (hp : D.mulVec p = χ j • p) : D.mulVec x = χ j • x := by
    let v := D.mulVec x - χ j • x
    have hav : A.mulVec v = χ j • v := by
      unfold v
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,comm,← Matrix.mulVec_mulVec,hx,
        Matrix.mulVec_smul,hx,Matrix.mulVec_add,Matrix.mulVec_smul,hp,smul_add,smul_sub]
      abel
    have hdv : D.mulVec v = - (χ j • v) := by
      unfold v
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← pow_two,hd,Matrix.one_mulVec,
        Matrix.mulVec_smul,smul_sub,smul_smul,← pow_two,he,one_smul]
      abel
    apply sub_eq_zero.mp
    apply no_negative (v := v) ht
    rw [← hda,← Matrix.mulVec_mulVec,hav,Matrix.mulVec_smul,hdv,
      smul_neg,smul_smul,← pow_two,he,one_smul]
  obtain ⟨k,hk⟩ := k
  induction k with
  | zero =>
    apply step _ 0
    · simpa [A] using hw j ⟨0,hk⟩
    · simp
  | succ k ih =>
    apply step _ _ _ (ih (by omega))
    simpa [A] using hw j ⟨k+1,hk⟩

end

local instance deckCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance deckDiffL : Differential L := ⟨CompanionJets.laurentD⟩
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_deck_basis (r : ℕ) (hr : 2 ≤ r) :
    ∃ w : Basis (Index (@alternatingHeight r)) ℂ (Fin (r^2/4) → ℂ),
      ∀ (j : Fin r) (k : Fin (alternatingHeight j)),
        ((alternatingFrame r hr).closed.actionMatrix (alternatingDeck r hr)).mulVec
          (w ⟨j,k⟩) = (-1 : ℂ)^j.val • w ⟨j,k⟩ := by
  let B := alternatingFrame r hr
  let t (c : ℂ) := alternatingOrigin r hr (Multiplicative.ofAdd c)
  let d := alternatingDeck r hr
  have hd : d^2 = 1 := alternatingDeck_square _ _
  have hc (c : ℂ) : Commute d (t c) := alternatingDeck_commute _ _ _
  have he : (t 1 * d)^2 = t 2 := by
    rw [(hc 1).symm.mul_pow,hd,mul_one,pow_two (t 1)]
    dsimp [t]
    rw [← map_mul,show Multiplicative.ofAdd (1:ℂ) * Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd 2 from congrArg Multiplicative.ofAdd (by norm_num : (1:ℂ)+1=2)]
  have hn := ((alternatingOrigin_blocks r hr (c := 1) one_ne_zero).alternating_square_index hr).1
  change ((B.closed.actionMatrix (t 1*d))^2-1)^(r-1) = 0 at hn
  rw [pow_two (B.closed.actionMatrix _),← Frame.actionMatrix_mul,← pow_two (t 1*d),he] at hn
  have hb := alternatingOrigin_blocks r hr (c := 2) (by norm_num)
  rw [Frame.actionMatrix_mul] at hb
  refine sign_blocks hb (fun j => ?_) ?_ ?_ hn
  · rw [← pow_mul,mul_comm j.val,pow_mul,neg_one_sq,one_pow]
  · rw [pow_two (Frame.actionMatrix _ _),← Frame.actionMatrix_mul,← pow_two (alternatingDeck r hr),alternatingDeck_square,Frame.actionMatrix_one]
  · rw [← Frame.actionMatrix_mul,← Frame.actionMatrix_mul,(alternatingDeck_commute _ _ _).eq]

theorem alternating_four_variation : RankOneVariation (alternatingFrame 4 (by decide)).image := by
  let B := alternatingFrame 4 (by decide)
  let σ := alternatingDeck 4 (by decide)
  let A := B.closed.actionMatrix σ
  have hσ : σ ≠ 1 := alternatingDeck_ne_one _ _ (by decide)
  obtain ⟨w,hw⟩ := alternating_deck_basis 4 (by decide)
  let i : Index (@alternatingHeight 4) := ⟨1,⟨0,by decide⟩⟩
  refine ⟨_,⟨σ,rfl⟩,?_,w i,w.ne_zero i,fun x => ?_⟩
  · intro he
    exact hσ (B.linearAction_injective (he.trans (map_one _).symm))
  change ∃ c : ℂ, A.mulVec x - x = c • w i
  have step (j : Index (@alternatingHeight 4)) :
      ∃ c : ℂ, A.mulVec (w j) - w j = c • w i := by
    obtain ⟨j,k,hk⟩ := j
    change k < 4-1-2*j.val at hk
    rw [show A.mulVec (w ⟨j,⟨k,hk⟩⟩) = _ from hw _ _]
    rcases show j.val = 0 ∨ j.val = 1 by omega with hj|hj
    · exact ⟨0,by rw [hj,pow_zero,one_smul,sub_self,zero_smul]⟩
    · have hv : j = 1 := Fin.ext hj
      subst j
      have hl : k = 0 := by simp at hk; omega
      subst k
      exact ⟨(-1 : ℂ)^(1 : Fin 4).val - 1, by rw [sub_smul,one_smul]⟩
  choose c hc using step
  refine ⟨∑ j,w.repr x j * c j,?_⟩
  conv_lhs => rw [← w.sum_repr x]
  rw [Matrix.mulVec_sum,← Finset.sum_sub_distrib,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_smul,← smul_sub,hc,smul_smul]

end
end BinomialPowerSums.SeedGalois
