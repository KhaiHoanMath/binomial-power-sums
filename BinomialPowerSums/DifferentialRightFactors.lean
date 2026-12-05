import BinomialPowerSums.CanonicalLaurentPeriods
import BinomialPowerSums.MinimalDifferentialModule
import BinomialPowerSums.DifferentialOperatorTransfer

/-! # Right division by a least-order differential annihilator

A differential operator is stored by the coefficients of its powers of `∂`.
If `L` has order `d`, then `∂ʲ L` has order `d+j` and the same leading
coefficient. Subtracting a multiple of this derivative lowers the order of
any proposed dividend. On a formal series annihilated by `L`, the remainder
still acts by zero. Minimality forces the final remainder to vanish.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation HarmonicPeriods RelativePeriodAlgebra Filter
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section

private abbrev K := RatFunc ℚ
private abbrev Op := ℕ →₀ K
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

/-- Product of rational differential operators in normal form. The summand
for a left coefficient `cᵢ` is `cᵢ ∂ⁱ L`, with every derivative acting by
the Leibniz rule on the coefficients of the right factor. -/
def differentialRightProduct (L : ℕ →₀ RatFunc ℚ) :
    (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] (ℕ →₀ RatFunc ℚ) :=
  Finsupp.linearCombination _ (fun i ↦ (operatorConnection.deriv^[i]) L)

private theorem d_succ (a : Op) (n : ℕ) :
    operatorConnection.deriv a (n+1) = rationalParameter.deriv (a (n+1)) + a n := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply,ha,hb]; abel
  | single j c =>
    simp only [operatorConnection, Finsupp.liftAddHom_apply_single, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, Finsupp.add_apply]
    by_cases hj : j=n+1 <;> simp [Finsupp.single_apply,hj]

/-- Left differentiation raises the order and preserves the leading coefficient. -/
private theorem iterate_top {d : ℕ} (L : Op) (hl : ∀ n, d<n → L n=0) (j : ℕ) :
    ((operatorConnection.deriv^[j]) L) (d+j) = L d ∧
    ∀ n, d+j<n → ((operatorConnection.deriv^[j]) L) n=0 := by
  induction j with
  | zero => simpa using hl
  | succ j hj =>
    rw [Function.iterate_succ_apply']
    constructor
    · rw [show d+(j+1)=(d+j)+1 by omega, d_succ, hj.2 _ (by omega), map_zero, zero_add, hj.1]
    · intro n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      rw [d_succ, hj.2 _ (by omega), hj.2 _ (by omega), map_zero, add_zero]

/-- Division in any subspace of operators closed under left differentiation. -/
private theorem mem_range_of_bounded_support {d : ℕ} (S : Submodule K Op) (L : Op)
    (hmin : ∀ a ∈ S, (∀ n, d ≤ n → a n=0) → a=0)
    (htop : ∀ n, d<n → L n=0) (hd : L d≠0) (hL : L ∈ S)
    (hs : ∀ a ∈ S, operatorConnection.deriv a∈S)
    (e : ℕ) : ∀ a ∈ S, (∀ n, e≤n → a n=0) → a∈(differentialRightProduct L).range := by
  induction e with
  | zero =>
    intro a _ ha
    have h : a=0 := by ext n; exact ha n (Nat.zero_le n)
    rw [h]
    exact Submodule.zero_mem _
  | succ e ih =>
    intro a ha h
    by_cases he : e<d
    · rw [hmin a ha fun n hn ↦ h n (by omega)]
      exact Submodule.zero_mem _
    let j := e-d
    have hj : d+j=e := by dsimp [j]; omega
    let T := (operatorConnection.deriv^[j]) L
    have hT := iterate_top L htop j
    rw [hj] at hT
    have hTs : T∈S := by
      change (operatorConnection.deriv^[j]) L∈S
      exact Set.MapsTo.iterate (s := (S : Set Op)) (fun x hx ↦ hs x hx) j hL
    let c := a e / L d
    have hca : a-c • T ∈ (differentialRightProduct L).range := by
      apply ih _ (S.sub_mem ha (S.smul_mem c hTs))
      intro n hn
      rcases hn.eq_or_lt with rfl | hn
      · simp [T,hT.1,c,hd]
      · simp [T,hT.2 _ hn,h n hn]
    have hct : c • T∈(differentialRightProduct L).range := by
      exact ⟨Finsupp.single j c, Finsupp.linearCombination_single _ _ _⟩
    simpa using Submodule.add_mem _ hca hct

/-- The finite vector of coefficients, extended by zero in all higher orders. -/
def differentialCoefficients {m : ℕ} (a : Fin m → RatFunc ℚ) : ℕ →₀ RatFunc ℚ :=
  ∑ i, Finsupp.single i.val (a i)

private theorem differentialCoefficients_at {m : ℕ} (a : Fin m → K) (n : ℕ) :
    differentialCoefficients a n = if h : n<m then a ⟨n,h⟩ else 0 := by
  classical
  rw [differentialCoefficients, Finsupp.finsetSum_apply]
  split_ifs with hn
  · let i : Fin m := ⟨n,hn⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro b _ h
      exact Finsupp.single_eq_of_ne (fun e ↦ h (Fin.ext e.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    exact Finsupp.single_eq_of_ne (by have := b.isLt; omega)

private theorem formalJetMap_vector {m : ℕ} (a : Fin m → K) (f : Series) :
    formalJetMap f (differentialCoefficients a) = ∑ i, a i • laurentJet f i.val := by
  simp [differentialCoefficients, formalJetMap, laurentJet]

private theorem differentialCoefficients_eq {m : ℕ} (a : Op) (hb : ∀ n, m ≤ n → a n=0) :
    differentialCoefficients (fun i : Fin m ↦ a i.val)=a := by
  ext n
  rw [differentialCoefficients_at]
  split_ifs with h
  · rfl
  · exact (hb n (by omega)).symm

/-- Every rational operator annihilating a formal series is a left multiple
of any least-order operator with nonzero leading coefficient. Equality holds
coefficientwise in the normal form of the differential Ore algebra. -/
theorem differential_right_division {μ k : ℕ} {f : Series}
    (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ)
    {L : Fin (μ+1) → RatFunc ℚ} (hL : RationalOperatorAnnihilates L f)
    (hm : L (Fin.last μ) ≠ 0) {R : Fin (k+1) → RatFunc ℚ} (hR : RationalOperatorAnnihilates R f) :
    ∃ C, differentialRightProduct (differentialCoefficients L) C = differentialCoefficients R := by
  let S := LinearMap.ker (formalJetMap f)
  have hor (a : Op) (ha : a∈S) : operatorConnection.deriv a∈S := by
    change formalJetMap f a=0 at ha
    change formalJetMap f (operatorConnection.deriv a)=0
    rw [← formalJetMap_horizontal, ha, map_zero]
  have hmin (a : Op) (ha : a∈S) (hb : ∀ n, μ ≤ n → a n=0) : a=0 := by
    let b (i : Fin μ) := a i.val
    have he : differentialCoefficients b=a := differentialCoefficients_eq _ hb
    change formalJetMap f a=0 at ha
    rw [← he,formalJetMap_vector] at ha
    have hz := Fintype.linearIndependent_iff.mp (independent_jets_of_least hμ) b ha
    rw [← he]
    have hbz : b=0 := funext hz
    simp [hbz,differentialCoefficients]
  apply mem_range_of_bounded_support S (differentialCoefficients L) hmin _ _ _ hor (k+1)
  · change formalJetMap f (differentialCoefficients R)=0
    rw [formalJetMap_vector]
    exact hR
  · intro n hn
    simp [differentialCoefficients_at, show ¬n<k+1 by omega]
  · intro n hn
    simp [differentialCoefficients_at, show ¬n<μ+1 by omega]
  · rw [differentialCoefficients_at, dif_pos (Nat.lt_succ_self _)]
    exact hm
  · change formalJetMap f (differentialCoefficients L)=0
    rw [formalJetMap_vector]
    exact hL

/-- Evaluation of the product of two differential operators is composition:
after the right factor acts on a series, the left factor differentiates
the resulting Laurent series. -/
theorem formalJetMap_differentialRightProduct (f : Series) (L C : ℕ →₀ RatFunc ℚ) :
    formalJetMap f (differentialRightProduct L C) =
      Finsupp.linearCombination (RatFunc ℚ) (fun i ↦ (CentralBinomialGeometry.expansionConnection.deriv^[i])
        (formalJetMap f L)) C := by
  have hi (n : ℕ) : formalJetMap f ((operatorConnection.deriv^[n]) L) =
      (CentralBinomialGeometry.expansionConnection.deriv^[n]) (formalJetMap f L) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← formalJetMap_horizontal, ih]
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n c => simp [differentialRightProduct, hi]

/-- The full kernel on finitely supported operators is the left ideal
generated by a least-order annihilator. Its leading coefficient can be
any nonzero rational function. -/
theorem ker_formalJetMap_eq_differentialRightProduct_range {μ : ℕ} {f : Series}
    (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ)
    {L : Fin (μ+1) → RatFunc ℚ} (hL : RationalOperatorAnnihilates L f)
    (hm : L (Fin.last μ) ≠ 0) :
    LinearMap.ker (formalJetMap f) = (differentialRightProduct (differentialCoefficients L)).range := by
  apply le_antisymm
  · intro a ha
    let k := a.support.sup id
    let R (i : Fin (k+1)) := a i.val
    have he : differentialCoefficients R=a := by
      apply differentialCoefficients_eq
      intro n hn
      apply Finsupp.notMem_support_iff.mp
      intro h
      have : n ≤ k := Finset.le_sup (f := id) h
      omega
    rw [← he]
    apply differential_right_division hμ hL hm
    change ∑ i, R i • laurentJet f i.val = 0
    rwa [← formalJetMap_vector,he]
  · rintro a ⟨C,rfl⟩
    change formalJetMap f (differentialRightProduct (differentialCoefficients L) C)=0
    have hzero : formalJetMap f (differentialCoefficients L)=0 := (formalJetMap_vector L f).trans hL
    rw [formalJetMap_differentialRightProduct, hzero]
    have hz (i : ℕ) : (CentralBinomialGeometry.expansionConnection.deriv^[i]) 0=0 :=
      Function.iterate_fixed (map_zero _) i
    simp [Finsupp.linearCombination_apply,hz]

/-- The monic minimal differential operator generates the full annihilator
left ideal of any D-finite rational formal power series. -/
theorem exists_monic_principal_differential_annihilator (f : Series) (hf : DFinite f) :
    ∃ μ, IsLeast {n | HasRationalOrderAtMost n f} μ ∧ ∃ L : Fin (μ+1) → RatFunc ℚ,
      L (Fin.last μ) = 1 ∧ RationalOperatorAnnihilates L f ∧
        ∀ (k : ℕ) (R : Fin (k+1) → RatFunc ℚ), RationalOperatorAnnihilates R f ↔
          ∃ C, differentialRightProduct (differentialCoefficients L) C = differentialCoefficients R := by
  obtain ⟨μ,hμ⟩ := least_rational_differential_order hf
  obtain ⟨L,⟨hm,hL⟩,_⟩ := existsUnique_monic_of_least hμ
  refine ⟨μ,hμ,L,hm,hL,fun k R ↦ ?_⟩
  change (∑ i, R i • laurentJet f i.val)=0 ↔ _
  rw [← formalJetMap_vector, ← LinearMap.mem_ker,
      ker_formalJetMap_eq_differentialRightProduct_range hμ hL (hm ▸ one_ne_zero)]
  rfl

open Companions Finset

/-- Every differential equation of a positive-degree ordinary representative
has the monic minimal operator of the original sum as a right factor. -/
theorem ordinary_differential_right_factor {μ k s J : ℕ} {c u : ℕ → ℚ}
    {L : Fin (μ+1) → RatFunc ℚ} {R : Fin (k+1) → RatFunc ℚ}
    (hμ : IsLeast {n | HasRationalOrderAtMost n
        (PowerSeries.mk (fun i ↦ (ordinary (s+1) i : ℚ)))} μ)
    (hL : RationalOperatorAnnihilates L (PowerSeries.mk (fun i ↦ (ordinary (s+1) i : ℚ))))
    (hm : L (Fin.last μ) = 1) (hR : RationalOperatorAnnihilates R (PowerSeries.mk u))
    (hn : ∃ i, R i ≠ 0) (hJ : 0 < J) (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n) :
    ∃ C, differentialRightProduct (differentialCoefficients L) C = differentialCoefficients R :=
  differential_right_division hμ hL (hm ▸ one_ne_zero) (hR.ordinary_seed hn hJ hc he)

/-- The same right factorization for every admissible positive-degree
alternating combination, after any finite changes to its coefficients. -/
theorem alternating_differential_right_factor {μ k s J : ℕ} {c u : ℕ → ℚ}
    {L : Fin (μ+1) → RatFunc ℚ} {R : Fin (k+1) → RatFunc ℚ}
    (hμ : IsLeast {n | HasRationalOrderAtMost n
        (PowerSeries.mk (fun i ↦ (alternating (s+1) i : ℚ)))} μ)
    (hL : RationalOperatorAnnihilates L (PowerSeries.mk (fun i ↦ (alternating (s+1) i : ℚ))))
    (hm : L (Fin.last μ) = 1) (hR : RationalOperatorAnnihilates R (PowerSeries.mk u))
    (hn : ∃ i, R i ≠ 0) (hJ : 0 < J) (hs : 2*J < s) (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j n) :
    ∃ C, differentialRightProduct (differentialCoefficients L) C = differentialCoefficients R :=
  differential_right_division hμ hL (hm ▸ one_ne_zero) (hR.alternating_seed hn hJ hs hc he)

end
end BinomialPowerSums.DifferentialBound
