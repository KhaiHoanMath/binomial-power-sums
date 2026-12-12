import BinomialPowerSums.SeedJetEnumeration
import BinomialPowerSums.PrimeJetCubicPair
import Mathlib.Data.Nat.Pairing

/-! # One enumeration for all companion series

Pair the family and exponent code with the companion index. The first
three rows are precisely the cubic companions. The six entries of
Theorem 12.1 for these labels persist in a basis of the entire field.
Lengths for other labels are given by their actual relative degrees.
-/

namespace BinomialPowerSums.CompanionJets
open PrimeJet.CubicPair Set
open scoped LaurentSeries RatFunc
noncomputable section

def labelNumber : Label → ℕ
  | .ordinary n => 2*n
  | .alternating n => 2*n+1

def enumeration {t : Set Label} (a : CompanionIndex t) :=
  Nat.pair (labelNumber a.1.val) a.2.val

theorem enumeration_injective (t : Set Label) :
    Function.Injective (enumeration (t:=t)) := by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
  have hi : Function.Injective labelNumber := by
    intro f g h
    cases f <;> cases g <;> simp [labelNumber] at h ⊢ <;> omega
  have hab : a = b := Subtype.ext (hi h₁)
  subst b
  have hj : j = k := Fin.ext h₂
  subst k
  rfl

/-- The lengths in this basis are bounded above by the predicted order
for their label. They need not be known in advance. -/
theorem enumerated_basis (t : Set Label) :
    IsTranscendenceBasis (RatFunc ℂ)
      (initialTuple (RatFunc ℂ) (derivatives (t:=t)) (relativeDepth enumeration)) :=
  relative_basis t enumeration (enumeration_injective t)

private theorem cubic_order (a : CompanionIndex labels) :
    jetLength a = a.1.val.order := by
  obtain ⟨⟨f,hf⟩,j⟩ := a
  rcases show f = .ordinary 0 ∨ f = .alternating 0 from hf with rfl|rfl
  · change Fin 2 at j
    fin_cases j <;> simp [jetLength,Label.depth,Label.order,Label.correction,Label.homogeneous,Label.exponent]
  · change Fin 1 at j
    fin_cases j; simp [jetLength,Label.depth,Label.order,Label.correction,Label.homogeneous,Label.exponent]

theorem cubic_lengths (o : CompanionIndex labels → ℕ) (ho : Function.Injective o)
    (a : CompanionIndex labels) : relativeDepth o a = jetLength a := by
  classical
  let : Fintype labels := (show labels.Finite by simp [labels]).fintype
  have hsum : (∑ i, relativeDepth o i) = ∑ i : CompanionIndex labels, jetLength i := by
    have h : Algebra.trdeg (RatFunc ℂ) (jetField labels) = ↑(∑ i, relativeDepth o i) :=
      (relativeDepth_increments o).total ho
    rw [← transcendence_basis.cardinalMk_eq_trdeg,Cardinal.mk_fintype,
      Fintype.card_sigma] at h
    simp only [Fintype.card_fin] at h
    exact_mod_cast h.symm
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦
    (relativeDepth_le o i).trans_eq (cubic_order i).symm)).mp hsum a (Finset.mem_univ a)


private theorem first_rows {t : Set Label} (a : CompanionIndex t) :
    enumeration a < 4 ↔ a.1.val ∈ labels := by
  obtain ⟨⟨f,hf⟩,j⟩ := a
  change Nat.pair (labelNumber f) j.val < 4 ↔ f ∈ labels
  constructor
  · intro h
    have h₁ := Nat.max_sq_add_min_le_pair (labelNumber f) j.val
    have h₂ := Nat.pow_le_pow_left (le_max_left (labelNumber f) j.val) 2
    have hl : labelNumber f < 2 := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      omega
    cases f <;> simp [labels,labelNumber] at hl ⊢ <;> omega
  · rintro (rfl|h)
    · change Fin 2 at j
      fin_cases j
      · exact (by decide : Nat.pair 0 0 < 4)
      · exact (by decide : Nat.pair 0 1 < 4)
    · have h' : f = .alternating 0 := h
      subst f
      change Fin 1 at j
      fin_cases j
      exact (by decide : Nat.pair 1 0 < 4)

/-- For the full collection of labels, all three cubic companions
contribute exactly two derivatives each. -/
theorem global_cubic_lengths (i : CompanionIndex univ) (hi : i.1.val ∈ labels) :
    relativeDepth enumeration i = jetLength i := by
  let a : CompanionIndex labels := ⟨⟨i.1.val,hi⟩,i.2⟩
  have he : previous (RatFunc ℂ) derivatives enumeration i =
      previous (RatFunc ℂ) derivatives enumeration a := by
    unfold previous
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,k,hk⟩
      have hj' : enumeration j < enumeration i := hj
      have hc := (first_rows j).mp (hj'.trans ((first_rows i).mpr hi))
      exact ⟨⟨⟨j.1.val,hc⟩,j.2⟩,hj',k,hk⟩
    · rintro ⟨j,hj,k,hk⟩
      exact ⟨⟨⟨j.1.val,mem_univ _⟩,j.2⟩,hj,k,hk⟩
  have hd : relativeDepth enumeration i = relativeDepth enumeration a := by
    unfold relativeDepth
    dsimp only
    rw [he]
    rfl
  exact hd.trans (cubic_lengths _ (enumeration_injective labels) a)

end
end BinomialPowerSums.CompanionJets
