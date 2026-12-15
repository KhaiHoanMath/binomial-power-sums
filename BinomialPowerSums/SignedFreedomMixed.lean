import BinomialPowerSums.SignedFreedomRank
import BinomialPowerSums.CompanionBlocksRotatingAll

/-!
# Arbitrarily prescribed signed exponents in the mixed family

At every distinct signed exponent choose one positive index in its
companion range. The choices are simultaneous and may be unbounded.
One can also retain the varying ordinary pairs, the compatible individual
ordinary rows and, above any common bound for the chosen signed indices,
a further pair of signed rows per level.
-/

namespace BinomialPowerSums.SignedFreedom

open Coincident SignedHarmonicDigits CompanionJets Companions PrimeJet SharedPrime
  CompanionBlocks.Rotating
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ => rfl

variable {σ τ : Type*} {ι : Type}

theorem actual_reduced (e : τ → ℕ) (he : Function.Injective e) (hmin : ∀ i,4 ≤ e i) :
    LinearIndependent ℚ (fun i => halfReduced (e i - 1)) := by
  apply reduced_independent (fun i => e i-1)
  · intro i
    have := hmin i
    omega
  · intro i j hij
    apply he
    have hi := hmin i
    have hj := hmin j
    change e i-1=e j-1 at hij
    omega

variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)
    (e j : τ → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)

include hP hPQ hr hinj hne hd hc he hj hje in
theorem mixed :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) :=
  Mixed.arbitrary_of_reduced P Q hP hPQ r d hr hinj hne hd hc e j hj hje
    (actual_reduced e he (fun i => by have := hj i; have := hje i; omega))

include he hj hje in
/-- Individual signed rows may be prescribed at every exponent at once. -/
theorem signed :
    AlgebraicIndependent (field seeds)
      (fun i => series (alternatingCompanion (e i) (j i))) := by
  have h := mixed (fun _ => 3) (fun _ => 4) (fun _ => by decide) (fun _ => by decide)
    (fun _ : Empty => 5) (fun _ => 1) (fun i => nomatch i) (fun i => nomatch i)
    (fun i => nomatch i) (fun i => nomatch i) (by simp [Compatible]) e j he hj hje
  exact h.comp Sum.inl Sum.inl_injective

include he hj hje in
theorem signed_with_seeds :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (signed e j he hj hje)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

include hP hPQ hr hinj hne hd hc he hj hje

theorem mixed_with_pairs_and_seeds
    (k : ℕ) (hk : 0 < k) (hjk : ∀ i,j i ≤ k)
    (S T J : ι → ℕ) (hst : ∀ i,S i < T i) (hJ : ∀ i,k < J i)
    (hinjJ : Function.Injective J) (hw : ∀ i,J i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T J)
        (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
          (ordinaryFamily P Q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (Mixed.append_pairs P Q hP hPQ r d hr e j hj hje
      (mixed P Q hP hPQ r d hr hinj hne hd hc e j he hj hje)
      k hk hjk S T J hst hJ hinjJ hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.SignedFreedom
