import BinomialPowerSums.SeedMixtureOddLog
import BinomialPowerSums.QuarticJetLogAll

/-!
# An infinite simultaneous two-jet family

All odd ordinary exponents ≥ 3, the ordinary quartic and the alternating
cubic contribute their first two seed jets at once. Every other seed
value may be retained. So may any family already known to be algebraically
independent over the field of all seed derivatives.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open PrimeJet CompanionJets LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- F₃, F₄, T₃, F₅, F₇, F₉, ... -/
def labels : ℕ → Label
  | 0 => .ordinary 0
  | 1 => .ordinary 1
  | 2 => .alternating 0
  | n+3 => .ordinary (2*(n+1))

theorem labels_injective : Function.Injective labels := by
  rintro (_|_|_|m) (_|_|_|n) h <;> simp [labels] at h ⊢ <;> omega

def logs (n : ℕ) : L := projectiveSeedJet (labels n) 1

private theorem earlier_mem (j n : ℕ) (h : j < n+3) :
    labels j ∈ outer (2*(n+1)+3) := by
  match j with
  | 0 => exact ordinary_mem (by omega)
  | 1 => exact ordinary_mem (by omega)
  | 2 => exact dixon_mem (by omega)
  | j+3 => exact ordinary_mem (by omega)

private theorem first_three : AlgebraicIndepOn K logs (Set.Iio 3) := by
  let e (i : Set.Iio (3:ℕ)) : Fin 3 := ⟨i.val,i.prop⟩
  have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have he (i : Fin 3) : labels i.val = QuarticJet.LogPair.choices i := by
    fin_cases i <;> rfl
  unfold AlgebraicIndepOn
  convert! QuarticJet.LogPair.three_logs.comp e hi using 1
  funext i
  dsimp only [Function.comp_apply]
  rw [← he]
  rfl

private theorem initial (n : ℕ) : AlgebraicIndepOn K logs (Set.Iio (n+3)) := by
  induction n with
  | zero => exact first_three
  | succ n ih =>
    have hs : Set.Iio (n+1+3) = insert (n+3) (Set.Iio (n+3)) := by
      ext i
      simp only [Set.mem_Iio,Set.mem_insert_iff]
      omega
    rw [hs]
    apply ih.insert
    let E := seedDifferentialField (outer (2*(n+1)+3))
    have ht : Transcendental E.toSubalgebra (logs (n+3)) :=
      log_transcendental (n+1) (Nat.succ_pos _)
    refine ht.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)
    rintro _ ⟨i,hi,rfl⟩
    let f : outer (2*(n+1)+3) := ⟨labels i,earlier_mem i n hi⟩
    exact E.div_mem (seed_jet_mem _ f 1) (seed_jet_mem _ f 0)

/-- Simultaneous independence of infinitely many logarithmic derivatives. -/
theorem logarithmic_derivatives : AlgebraicIndependent K logs := by
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  obtain ⟨n,hn⟩ := ht.bddAbove
  let e (i : t) : Set.Iio (n+3) :=
    ⟨i.val,show i.val < n+3 by have := hn i.prop; omega⟩
  exact (initial n).comp e (fun _ _ h => Subtype.ext (congrArg (fun j : Set.Iio (n+3) => j.val) h))

def tuple : ℕ ⊕ Label → L := Sum.elim
  (fun i => jet ((labels i).companion (labels i).seedIndex) 1)
  (fun f => series (f.companion f.seedIndex))

/-- Retain all ordinary and alternating seeds, including those outside
the family supplying the additional first derivatives. -/
theorem all_seeds : AlgebraicIndependent K tuple :=
  (seeds_with_derivatives_iff labels).mpr logarithmic_derivatives

/-- The doublets of seed jets on the indicated infinite family. -/
theorem simultaneous_pairs :
    AlgebraicIndependent K (fun p : ℕ × Fin 2 =>
      jet ((labels p.1).companion (labels p.1).seedIndex) p.2.val) := by
  let e (p : ℕ × Fin 2) : ℕ ⊕ Label :=
    if p.2 = 0 then Sum.inr (labels p.1) else Sum.inl p.1
  have he : Function.Injective e := by
    rintro ⟨m,i⟩ ⟨n,j⟩
    fin_cases i <;> fin_cases j <;> simp [e,labels_injective.eq_iff]
  convert! all_seeds.comp e he using 1
  funext p
  rcases p with ⟨n,i⟩
  fin_cases i <;> rfl

theorem with_rows {ι : Type} {y : ι → L} (hy : AlgebraicIndependent (field seeds) y) :
    AlgebraicIndependent K (Sum.elim y tuple) := by
  let : Algebra K (field seeds) := (field seeds).toSubalgebra.algebra
  let : IsScalarTower K (field seeds) L :=
    .of_algebraMap_eq (R := K) (S := field seeds) (A := L) fun _ => rfl
  apply all_seeds.sumElim_of_tower (S := field seeds) _ hy
  rintro _ ⟨i,rfl⟩
  rcases i with i|i
  · exact ⟨⟨_,IntermediateField.subset_adjoin _ _
      ⟨labels i,(labels i).seedIndex,rfl,1,rfl⟩⟩,rfl⟩
  · exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨i,i.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.SeedMixture.OddSeeds
