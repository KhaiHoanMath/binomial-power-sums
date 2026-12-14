import BinomialPowerSums.MixedVariableCompanions
import BinomialPowerSums.PrescribedMixedTower

/-! # Repeated signed indices above a prescribed mixed family

After the signed indices of the finite base family, retain two prescribed
signed exponents at every higher index.  The ordinary family can still
be infinite, with its own individual admissible indices.  Exponents may
reappear at different signed indices whenever their recurrence ranges
allow it.
-/


namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local instance mixedTailSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance mixedTailSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

private theorem ordinary_mem_below {r j b : ℕ} (hr : 3 ≤ r)
    (hj : j < (r+1)/2) :
    series (ordinaryCompanion r j) ∈ MixedPairs.below b := by
  let a := r-3
  have ha : a+3=r := by dsimp [a]; omega
  have ha' : a+4=r+1 := by omega
  let q : Fin (Label.ordinary a).width := ⟨j,by
    change j < (a+4)/2
    rw [ha']
    exact hj⟩
  have h : series (ordinaryCompanion (a+3) j) ∈ MixedPairs.below b :=
    .inr ⟨_,q,_,companion_row _ _,
      Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,rfl⟩
  rwa [ha] at h

private theorem signed_mem_below {r j b : ℕ} (hr : 3 ≤ r)
    (hj : j < r/2) (hjb : j < b) :
    series (alternatingCompanion r j) ∈ MixedPairs.below b := by
  let a := r-3
  have ha : a+3=r := by dsimp [a]; omega
  let q : Fin (Label.alternating a).width := ⟨j,by
    change j < (a+3)/2
    rw [ha]
    exact hj⟩
  have h : series (alternatingCompanion (a+3) j) ∈ MixedPairs.below b :=
    .inr ⟨_,q,_,companion_row _ _,
      Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hjb⟩),0,rfl⟩
  rwa [ha] at h

/-- Two prescribed signed rows can be added at every index above all
indices in the finite signed base family.  No separation condition is
imposed between exponent choices at different indices. -/
theorem with_signed_tail {ι : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (hjr : ∀ i,j i < (r i+1)/2)
    (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2)
    (b : ℕ) (hb : 0 < b) (hkb : ∀ i,k i ≤ b)
    (S T : ℕ → ℕ) (hst : ∀ i,S i < T i)
    (hw : ∀ i,i+b+1 < (S i+4)/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (PrescribedMixed.alternatingTail b S T)
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun i ↦ series (ordinaryCompanion (r i) (j i))))) := by
  have hbase := at_most_six hn r j hr hinj hj e k he hk hke
  have hle : field seeds ≤ field (MixedPairs.below (b+1)) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (PrescribedMixed.alternatingTail b S T) :=
    PrescribedMixed.alternating_tail b hb S T hst hw
  have hm : Set.range
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun i ↦ series (ordinaryCompanion (r i) (j i)))) ⊆
      Set.range (algebraMap E L) := by
    rintro _ ⟨(i|i),rfl⟩
    · have hi : series (alternatingCompanion (e i) (k i)) ∈
          field (MixedPairs.below (b+1)) :=
        IntermediateField.subset_adjoin _ _
          (signed_mem_below (by have := hk i; have := hke i; omega)
            (hke i) (by have := hkb i; omega))
      exact ⟨⟨_,hi⟩,rfl⟩
    · have hi : series (ordinaryCompanion (r i) (j i)) ∈
          field (MixedPairs.below (b+1)) :=
        IntermediateField.subset_adjoin _ _
          (ordinary_mem_below (by have := hr i; omega) (hjr i))
      exact ⟨⟨_,hi⟩,rfl⟩
  exact hbase.sumElim_of_tower (S:=E) hm htail

/-- The complete mixed family and repeated signed tail remain
independent jointly with all ordinary and signed seed values. -/
theorem with_signed_tail_and_seeds {ι : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (hjr : ∀ i,j i < (r i+1)/2)
    (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2)
    (b : ℕ) (hb : 0 < b) (hkb : ∀ i,k i ≤ b)
    (S T : ℕ → ℕ) (hst : ∀ i,S i < T i)
    (hw : ∀ i,i+b+1 < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (PrescribedMixed.alternatingTail b S T)
        (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
          (fun i ↦ series (ordinaryCompanion (r i) (j i)))))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (with_signed_tail hn r j hr hinj hj hjr e k he hk hke b hb hkb S T hst hw)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedVariable
