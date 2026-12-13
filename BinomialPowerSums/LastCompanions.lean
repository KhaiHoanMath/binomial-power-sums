import BinomialPowerSums.PrescribedMixedTower

/-!
# Every last positive companion, with every seed

The ordinary family contributes all exponents at least three and the
alternating family all exponents at least four. The alternating cubic
has only its seed. No exponent is omitted from either family.
-/

namespace BinomialPowerSums.Coincident.LastCompanions

open CompanionJets Companions PrimeJet PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := LaurentSeries ℂ) fun _ => rfl

def label : ℕ ⊕ ℕ → Label
  | .inl n => .ordinary n
  | .inr n => .alternating (n+1)

def lastIndex (i : ℕ ⊕ ℕ) : Fin (label i).width :=
  ⟨i.elim id id / 2 + 1,by cases i <;> simp only [label,Label.width,Sum.elim_inl,
    Sum.elim_inr,id_eq] <;> omega⟩

theorem lastIndex_is_last (i : ℕ ⊕ ℕ) : (lastIndex i).val+1=(label i).width := by
  cases i <;> simp only [lastIndex,label,Label.width,Sum.elim_inl,Sum.elim_inr,id_eq] <;> omega

theorem lastIndex_positive (i : ℕ ⊕ ℕ) : 0 < (lastIndex i).val := by
  exact Nat.zero_lt_succ _

theorem label_injective : Function.Injective label := by
  rintro (a|a) (b|b) h <;> simp_all [label]

def values (i : ℕ ⊕ ℕ) : LaurentSeries ℂ := series ((label i).companion (lastIndex i))

private abbrev I := (ℕ × Fin 2) ⊕ (Fin 3 ⊕ ((ℕ × Fin 2) ⊕ ℕ))

private def tag : I → Label × ℕ
  | .inl (i,z) => (.alternating (2*i+3+z.val),i+2)
  | .inr (.inl z) => (.alternating (z.val+1),1)
  | .inr (.inr (.inl (i,z))) => (.ordinary (2*i+2+z.val),i+2)
  | .inr (.inr (.inr n)) => (.ordinary n,1)

private def entry : Label × ℕ → LaurentSeries ℂ
  | (.ordinary s,j) => series (ordinaryCompanion (s+3) j)
  | (.alternating u,j) => series (alternatingCompanion (u+3) j)

private theorem entry_eq (f : Label) (j : Fin f.width) :
    entry (f,j.val)=series (f.companion j) := by cases f <;> rfl

private theorem tagged_independent :
    AlgebraicIndependent (field seeds) (fun i => entry (tag i)) := by
  have h := PrescribedMixed.independent 1 1 3 4 5
    (fun i => 2*i+2) (fun i => 2*i+3) (fun i => 2*i+2) (fun i => 2*i+3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i => by omega) (fun i => by omega) (fun i => by omega) (fun i => by omega)
  convert h using 1
  funext z
  rcases z with ⟨i,z⟩|(z|(⟨i,z⟩|n))
  · fin_cases z <;> rfl
  · fin_cases z <;> rfl
  · fin_cases z
    · exact (ordinary_tail_value 1 (fun i => 2*i+2) (fun i => 2*i+3) i 0).symm
    · exact (ordinary_tail_value 1 (fun i => 2*i+2) (fun i => 2*i+3) i 1).symm
  · exact (ordinary_base_value 1 (fun i => 2*i+2) (fun i => 2*i+3) n).symm

private theorem covered (a : ℕ ⊕ ℕ) : (label a,(lastIndex a).val) ∈ Set.range tag := by
  rcases a with n|n
  · by_cases h : n < 2
    · refine ⟨.inr (.inr (.inr n)),?_⟩
      change (Label.ordinary n,1)=(Label.ordinary n,n/2+1)
      congr 1
      omega
    · let i := (n-2)/2
      let z : Fin 2 := ⟨(n-2)%2,Nat.mod_lt _ (by decide)⟩
      have he : (n-2)%2+2*((n-2)/2)+2=n := by
        rw [Nat.mod_add_div]
        exact Nat.sub_add_cancel (by omega)
      have ht : 2*i+2+z.val=n := by dsimp only [i,z]; omega
      refine ⟨.inr (.inr (.inl (i,z))),?_⟩
      change (Label.ordinary (2*i+2+z.val),i+2)=(Label.ordinary n,n/2+1)
      exact Prod.ext (congrArg Label.ordinary ht) (by dsimp only [i]; omega)
  · by_cases h : n < 2
    · interval_cases n
      · exact ⟨.inr (.inl 0),rfl⟩
      · exact ⟨.inr (.inl 1),rfl⟩
    · let i := (n-2)/2
      let z : Fin 2 := ⟨(n-2)%2,Nat.mod_lt _ (by decide)⟩
      have he : (n-2)%2+2*((n-2)/2)+2=n := by
        rw [Nat.mod_add_div]
        exact Nat.sub_add_cancel (by omega)
      have ht : 2*i+3+z.val=n+1 := by dsimp only [i,z]; omega
      refine ⟨.inl (i,z),?_⟩
      change (Label.alternating (2*i+3+z.val),i+2)=(Label.alternating (n+1),n/2+1)
      exact Prod.ext (congrArg Label.alternating ht) (by dsimp only [i]; omega)

/-- The last positive companion of every ordinary exponent at least
three and every alternating exponent at least four, jointly independent
over all derivatives of all seed functions. -/
theorem independent : AlgebraicIndependent (field seeds) values := by
  have hm (a : ℕ ⊕ ℕ) : ∃ i, tag i=(label a,(lastIndex a).val) := covered a
  choose e he using hm
  have hinj : Function.Injective e := by
    intro a b hab
    apply label_injective
    have h := congrArg tag hab
    rw [he,he] at h
    exact congrArg Prod.fst h
  have h := tagged_independent.comp e hinj
  change AlgebraicIndependent (field seeds)
    (fun a => series ((label a).companion (lastIndex a)))
  simpa only [Function.comp_def,he,entry_eq] using h

/-- Every seed and every last positive canonical companion, simultaneously
over the original rational-function field. -/
theorem with_all_seeds : AlgebraicIndependent (RatFunc ℂ)
    (Sum.elim values (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _ independent
  rintro _ ⟨f,rfl⟩
  have hi : series (f.companion f.seedIndex) ∈ field seeds :=
    IntermediateField.subset_adjoin (RatFunc ℂ) seeds ⟨f,f.seedIndex,rfl,0,rfl⟩
  exact ⟨⟨_,hi⟩,rfl⟩

end
end BinomialPowerSums.Coincident.LastCompanions
