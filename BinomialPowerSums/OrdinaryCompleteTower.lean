import BinomialPowerSums.OrdinaryCompleteRectangle
import BinomialPowerSums.CompanionBlocksSignedPairs
import BinomialPowerSums.SharedPrimeMixed
import BinomialPowerSums.LucasFamilySeeds

/-!
# A simultaneous mixed tower based on the three-by-two rectangle

All three ordinary exponents can occur at both indices 1 and 2. At
every larger index the two ordinary exponents can be chosen anew.
Adjoin further singleton ordinary exponents, one first signed row, two
signed rows at each larger admissible index, and the full seed family.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open PrimeJet SharedPrime HarmonicDigits CompanionJets Companions CompanionBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

variable {ι κ : Type} {σ : Type*}

def choice (P Q : ι → ℕ) (z : ι × Fin 2) : ℕ := ![P z.1,Q z.1] z.2

def ordinaryRows (r j : σ → ℕ) := fun i ↦ series (ordinaryCompanion (r i) (j i))

theorem higher_pairs (P Q J : ι → ℕ) (hp : ∀ i, 3 ≤ P i) (hpq : ∀ i, P i < Q i)
    (hj : ∀ i, 3 ≤ J i) (hinj : Function.Injective J) :
    AlgebraicIndependent (field (seeds ∪ SharedPrime.lower 3))
      (ordinaryRows (choice P Q) (fun z ↦ J z.1)) := by
  refine independent_by_rank (κ:=Fin 2) J hinj
    (fun i a ↦ series (ordinaryCompanion (choice P Q (i,a)) (J i)))
    (field (seeds ∪ SharedPrime.lower 3))
    (fun i ↦ field (seeds ∪ SharedPrime.lower (J i))) ?_ ?_ ?_
  · intro i
    apply IntermediateField.adjoin.mono
    rintro y (h|⟨s,j,d,hj',rfl⟩)
    · exact .inl h
    · exact .inr ⟨s,j,d,hj'.trans_le (hj i),rfl⟩
  · intro i
    have hp' := hp i
    have hq' := hpq i
    have h := ordinary_pair_over_lower (s:=P i-1) (t:=Q i-1)
      (j:=J i) (by omega) (by omega) (by have := hj i; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P i),Nat.sub_add_cancel (by omega : 1 ≤ Q i)] at h
    convert h using 1
    funext a
    fin_cases a <;> rfl
  · intro i l h a
    have he : 1 ≤ choice P Q (l,a) := by
      have := hp l
      have := hpq l
      fin_cases a <;> simp [choice] <;> omega
    apply IntermediateField.subset_adjoin
    refine .inr ⟨choice P Q (l,a)-1,J l,0,h,?_⟩
    rw [Nat.sub_add_cancel he]
    rfl

abbrev Index (ι : Type) := (ι × Fin 2) ⊕ (Fin 3 × Fin 2)

def powers (r : Fin 3 → ℕ) (P Q : ι → ℕ) : Index ι → ℕ :=
  Sum.elim (choice P Q) (fun z ↦ r z.1)

def indices (J : ι → ℕ) : Index ι → ℕ :=
  Sum.elim (fun z ↦ J z.1) (fun z ↦ z.2.val + 1)

theorem powers_min (r : Fin 3 → ℕ) (hr : ∀ i, 3 ≤ r i)
    (P Q : ι → ℕ) (hp : ∀ i, 3 ≤ P i) (hpq : ∀ i, P i < Q i) :
    ∀ z, 3 ≤ powers r P Q z := by
  rintro (⟨i,k⟩|z)
  · fin_cases k
    · exact hp i
    · exact (hp i).trans (hpq i).le
  · exact hr _

/-- At both initial levels three rows are present. The two exponents
at any subsequent level may be taken from the initial triple or outside
it, independently at each index. -/
theorem tower (r : Fin 3 → ℕ) (hr : ∀ i, 3 ≤ r i) (hm : StrictMono r)
    (P Q J : ι → ℕ) (hp : ∀ i, 3 ≤ P i) (hpq : ∀ i, P i < Q i)
    (hj : ∀ i, 3 ≤ J i) (hinj : Function.Injective J) :
    AlgebraicIndependent K (ordinaryRows (powers r P Q) (indices J)) := by
  have hle : K ≤ field (seeds ∪ SharedPrime.lower 3) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let E := IntermediateField.extendScalars hle
  have h := (rectangle r hr hm).sumElim_of_tower (S:=E) (by
    rintro _ ⟨z,rfl⟩
    have hi : series (ordinaryCompanion (r z.1) (z.2.val+1)) ∈
        field (seeds ∪ SharedPrime.lower 3) := by
      apply IntermediateField.subset_adjoin
      refine .inr ⟨r z.1-1,z.2.val+1,0,by omega,?_⟩
      rw [Nat.sub_add_cancel (by have := hr z.1; omega : 1 ≤ r z.1)]
      rfl
    exact ⟨⟨_,hi⟩,rfl⟩) (higher_pairs P Q J hp hpq hj hinj)
  convert h using 1
  funext z
  cases z <;> rfl

/-- Any family of additional ordinary exponents, each occurring at
one arbitrarily prescribed positive index. -/
theorem tower_with_singletons (r : Fin 3 → ℕ) (hr : ∀ i, 3 ≤ r i) (hm : StrictMono r)
    (P Q J : ι → ℕ) (hp : ∀ i, 3 ≤ P i) (hpq : ∀ i, P i < Q i)
    (hj : ∀ i, 3 ≤ J i) (hinj : Function.Injective J)
    (e j : σ → ℕ) (he : ∀ i, 3 ≤ e i) (hei : Function.Injective e) (hj' : ∀ i, 0 < j i)
    (hsep : ∀ i l, e i ≠ powers r P Q l) :
    AlgebraicIndependent K (ordinaryRows (Sum.elim e (powers r P Q)) (Sum.elim j (indices J))) := by
  have h := append_rows (fun i ↦ ⟨e i,he i⟩) j
    (fun l ↦ ⟨powers r P Q l,powers_min r hr P Q hp hpq l⟩) (indices J)
    (fun _ _ h ↦ hei (congrArg Subtype.val h)) hj'
    (fun i l h ↦ hsep i l (congrArg Subtype.val h)) (tower r hr hm P Q J hp hpq hj hinj)
  convert h using 1
  funext z
  cases z <;> rfl

/-- Attach a first alternating row and arbitrary later pairs to any
independent ordinary family, even beyond the ordinary recurrence ranges. -/
theorem append_signed (e j : σ → ℕ) (he : ∀ i, 3 ≤ e i)
    (hi : AlgebraicIndependent K (ordinaryRows e j))
    (a : ℕ) (S T D : κ → ℕ) (hst : ∀ i, S i < T i)
    (hd : ∀ i, 2 ≤ D i) (hdi : Function.Injective D) (hw : ∀ i, D i < (S i+4)/2) :
    AlgebraicIndependent K (Sum.elim (HalfBlocks.towerRows S T D)
      (Sum.elim (fun _ : Unit ↦ series (alternatingCompanion (a+4) 1))
        (ordinaryRows e j))) := by
  let f := Label.alternating (a+1)
  let u : Fin f.width := ⟨1,by simp only [f,Label.width]; omega⟩
  have hm (i) : ordinaryRows e j i ∈ ordinaryJets := by
    refine ⟨e i-1,j i,0,?_⟩
    rw [Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)]
    rfl
  have hfirst := append_alternating (fun _ : Unit ↦ a+1) (fun _ ↦ u)
    (fun _ ↦ alternatingCompanion (a+4) 1) hi hm
    (fun _ ↦ companion_row f u) (fun _ ↦ Nat.zero_lt_succ 0)
    (fun _ _ _ ↦ Subsingleton.elim ..)
  have hle : K ≤ field (SignedPairs.base 2) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h ↦ .inl (.inl h))
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (HalfBlocks.towerRows S T D) :=
    SignedPairs.tower 1 (by decide) S T D hst hd hdi hw
  apply hfirst.sumElim_of_tower (S:=E) _ htail
  rintro _ ⟨(_|i),rfl⟩
  · have h : series (alternatingCompanion (a+4) 1) ∈ field (SignedPairs.base 2) :=
      IntermediateField.subset_adjoin _ _ (SignedPairs.signed_mem (by omega)
        (by omega) (by decide))
    exact ⟨⟨_,h⟩,rfl⟩
  · have h : ordinaryRows e j i ∈ field (SignedPairs.base 2) := by
      apply IntermediateField.subset_adjoin
      refine .inr ⟨e i-1,j i,?_⟩
      rw [U,rationalLift_apply,lift_mk,Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)]
      rfl
    exact ⟨⟨_,h⟩,rfl⟩

local instance tripleSeedAlgebra : Algebra (RatFunc ℂ) K :=
  (field seeds).toSubalgebra.algebra
local instance tripleSeedTower : IsScalarTower (RatFunc ℂ) K L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

/-- Both signs simultaneously with the full seed family. The ordinary
part has three rows at each of the first two indices, arbitrary pairs
at larger indices, and one further row at each fresh exponent.
The signed indices and exponent choices need no separation from the
ordinary ones. -/
theorem mixed_with_seeds (r : Fin 3 → ℕ) (hr : ∀ i, 3 ≤ r i) (hm : StrictMono r)
    (P Q J : ι → ℕ) (hp : ∀ i, 3 ≤ P i) (hpq : ∀ i, P i < Q i)
    (hj : ∀ i, 3 ≤ J i) (hinj : Function.Injective J)
    (e j : σ → ℕ) (he : ∀ i, 3 ≤ e i) (hei : Function.Injective e) (hj' : ∀ i, 0 < j i)
    (hsep : ∀ i l, e i ≠ powers r P Q l)
    (a : ℕ) (S T D : κ → ℕ) (hst : ∀ i, S i < T i)
    (hd : ∀ i, 2 ≤ D i) (hdi : Function.Injective D) (hw : ∀ i, D i < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (HalfBlocks.towerRows S T D)
        (Sum.elim (fun _ : Unit ↦ series (alternatingCompanion (a+4) 1))
          (ordinaryRows (Sum.elim e (powers r P Q)) (Sum.elim j (indices J)))))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  have h := tower_with_singletons r hr hm P Q J hp hpq hj hinj e j he hei hj' hsep
  have hmin : ∀ i, 3 ≤ Sum.elim e (powers r P Q) i := by
    rintro (i|l)
    · exact he i
    · exact powers_min r hr P Q hp hpq l
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (append_signed _ _ hmin h a S T D hst hd hdi hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
