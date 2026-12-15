import BinomialPowerSums.OrdinaryCompleteSeven
import BinomialPowerSums.SignedFreedomTowerMixed

/-!
# Repeated intermediate indices on both sides with one possible omission

Keep all the ordinary rows of the enlarged block. On the signed side
choose a terminal index at each of arbitrarily many distinct exponents.
At any number of distinct earlier indices from two onwards choose two
of those exponents whose terminal index is higher. At most one position
in the resulting signed family needs to be omitted.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open PrimeJet CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

variable {ι κ : Type*}

/-- The left summand indexes the prescribed terminal rows. The right
summand indexes the earlier pairs. -/
def signedPositions (e j : ι → ℕ) (a b : κ → ι) (k : κ → ℕ) : ι ⊕ (κ × Bool) → L :=
  Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
    (fun z ↦ series (alternatingCompanion (e (SignedFreedom.Tower.choose a b z))
      (SignedFreedom.Tower.index k z)))

set_option maxHeartbeats 800000 in
/-- Both types of signed positions take part in the exchange. The same
result holds for finite and infinite index sets. -/
theorem repeated_both_signs [Nonempty ι] (s : Fin 3 → ℕ)
    (hs : 2 ≤ s 0) (hm : StrictMono s)
    (e j : ι → ℕ) (he : Function.Injective e) (hj : ∀ i, 0 < j i)
    (hw : ∀ i, j i < e i/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i, e (a i) < e (b i))
    (hk : ∀ i, 2 ≤ k i) (ha : ∀ i, k i < j (a i)) (hb : ∀ i, k i < j (b i))
    (hki : Function.Injective k) :
    ∃ t : ι ⊕ (κ × Bool), AlgebraicIndependent K
      (Sum.elim (fun z : {z // z ≠ t} ↦ signedPositions e j a b k z.val) (fixedRows s)) := by
  obtain ⟨hr,hi,hn⟩ := singles_data s hs hm
  have hp := SignedFreedom.Tower.paired (fun _ ↦ s 1+3) (fun _ ↦ s 2+3)
    (fun _ ↦ by omega) (fun _ ↦ Nat.add_lt_add_right (hm (by decide : (1:Fin 3) < 2)) 3)
    (singles s) (fun _ ↦ 1) hr hi hn (fun _ ↦ by decide) (fun _ _ i _ ↦ hn i)
    e j he hj hw a b k hab hk ha hb hki
  have h : AlgebraicIndependent K (Sum.elim (signedPositions e j a b k) (retained s)) := by
    let f := Equiv.sumAssoc ι (κ × Bool) ((ℕ × Bool) ⊕ Fin 3)
    convert hp.comp f f.injective using 1
    funext z
    rcases z with (i|i)|i <;> rfl
  exact exchange_one (x:=fixedRows s) (ordinary_tag_independent s hs hm)
    h extra (retained_range s)

local instance tripleCrossSeedAlgebra : Algebra (RatFunc ℂ) K :=
  (field seeds).toSubalgebra.algebra
local instance tripleCrossSeedTower : IsScalarTower (RatFunc ℂ) K L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

/-- The same collection over the rational-function field, including all
the ordinary and signed seeds at once. -/
theorem repeated_both_signs_with_seeds [Nonempty ι] (s : Fin 3 → ℕ)
    (hs : 2 ≤ s 0) (hm : StrictMono s)
    (e j : ι → ℕ) (he : Function.Injective e) (hj : ∀ i, 0 < j i)
    (hw : ∀ i, j i < e i/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i, e (a i) < e (b i))
    (hk : ∀ i, 2 ≤ k i) (ha : ∀ i, k i < j (a i)) (hb : ∀ i, k i < j (b i))
    (hki : Function.Injective k) :
    ∃ t : ι ⊕ (κ × Bool), AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (fun z : {z // z ≠ t} ↦ signedPositions e j a b k z.val)
        (fixedRows s)) (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  obtain ⟨t,h⟩ := repeated_both_signs s hs hm e j he hj hw a b k hab hk ha hb hki
  refine ⟨t,LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) ?_ h⟩
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
