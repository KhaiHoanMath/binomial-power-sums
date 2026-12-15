import BinomialPowerSums.CompleteMixedTower

/-!
# Twelve full recurrence spaces

The ordinary spaces are the cubic, the quartic, and three increasing
exponents starting at five or six. The alternating spaces consist of
exponents three to seven together with two further prescribed ones.
Specializing gives all 25 entries through exponent seven and all 33
entries when the alternating list continues through exponent nine.
-/

namespace BinomialPowerSums.CompleteMixed

open Coincident DigitTangent Triples MixedSpaces CompanionJets Companions PrimeJet LucasRelations
open scoped LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000

abbrev Index := (ℕ × Fin 2) ⊕ (Triples.FamilyIndex ⊕ Low)

def left (u v n : ℕ) := alternatingLeft u v (n+1)
def right (u v n : ℕ) := alternatingRight u v (n+1)

def positions (s : Fin 3 → ℕ) (u v : ℕ) : Index → Label × ℕ
  | .inl (n,k) => (.alternating (![left u v n,right u v n] k + 1),n+3)
  | .inr (.inl z) => (.ordinary (ordinaryTag s z).1,(ordinaryTag s z).2)
  | .inr (.inr z) => (.alternating z.val.1,z.val.2)

theorem positions_independent (s : Fin 3 → ℕ) (hs : 2 ≤ s 0)
    (hm : StrictMono s) {u v : ℕ} (huv : u < v) :
    AlgebraicIndependent (field seeds) (fun z ↦ entry (positions s u v z)) := by
  have h := all_low (fun i ↦ (ordinaryTag s i).1+3) (fun i ↦ (ordinaryTag s i).2)
    (fun _ ↦ by omega) (by rintro (i | (⟨n,k⟩|⟨l,k⟩)) <;> simp [ordinaryTag])
    (ordinary_tag_independent s hs hm) (left u v) (right u v) (fun n ↦ n+3)
    (fun n ↦ alternating_order huv (n+1)) (fun n ↦ by omega)
    (fun _ _ h ↦ Nat.add_right_cancel h) (fun n ↦ alternating_range u v (n+1))
  convert h using 1
  funext z
  rcases z with ⟨n,k⟩ | (i|i) <;> rfl

private theorem ordinary (s : Fin 3 → ℕ) (hl : s 0 ≤ 3) (i : Fin 3)
    (j : Fin (Label.ordinary (s i)).width) (hj : 0 < j.val) :
    (s i,j.val) ∈ Set.range (ordinaryTag s) := by
  by_cases h : j.val ≤ 2
  · exact ⟨.inr (.inr (i,⟨j.val-1,by omega⟩)), Prod.ext rfl (Nat.sub_add_cancel hj)⟩
  have hi : i ≠ 0 := by
    intro he
    subst i
    have := j.isLt
    change j.val < (s 0+4)/2 at this
    omega
  fin_cases i
  · contradiction
  · exact ⟨.inr (.inl (j.val-3,0)),Prod.ext rfl (Nat.sub_add_cancel (by omega : 3 ≤ j.val))⟩
  · exact ⟨.inr (.inl (j.val-3,1)),Prod.ext rfl (Nat.sub_add_cancel (by omega : 3 ≤ j.val))⟩

theorem signed (s : Fin 3 → ℕ) (u v a : ℕ) (ha : a ≤ 4 ∨ a=u+2 ∨ a=v+2)
    (j : Fin (Label.alternating a).width) (hj : 0 < j.val) :
    (Label.alternating a,j.val) ∈ Set.range (positions s u v) := by
  have hw : j.val < (a+3)/2 := j.isLt
  by_cases h : j.val ≤ 2
  · exact ⟨.inr (.inr ⟨(a,j.val),hj,h,hw⟩),rfl⟩
  let n := j.val-3
  have hn : n+3 = j.val := Nat.sub_add_cancel (by omega)
  rcases ha with h|h|h
  · omega
  · have hh : n+1+2 < (u+5)/2 := by omega
    exact ⟨.inl (n,0),Prod.ext (by simp [positions,left,alternatingLeft,hh,h]) hn⟩
  have hh : n+1+2 < (v+5)/2 := by omega
  by_cases h' : n+1+2 < (u+5)/2
  · exact ⟨.inl (n,1),Prod.ext (by simp [positions,right,alternatingRight,h',h]) hn⟩
  · exact ⟨.inl (n,0),Prod.ext (by simp [positions,left,alternatingLeft,h',hh,h]) hn⟩

def Covered (s : Fin 3 → ℕ) (u v : ℕ) (f : Label) : Prop :=
  f = .ordinary 0 ∨ f = .ordinary 1 ∨ (∃ i, f = .ordinary (s i)) ∨
    ∃ a, f = .alternating a ∧ (a ≤ 4 ∨ a=u+2 ∨ a=v+2)

theorem spaces {ι : Type} {F : ι → Label} (s : Fin 3 → ℕ)
    (hs : 2 ≤ s 0) (hl : s 0 ≤ 3) (hm : StrictMono s) {u v : ℕ} (huv : u < v)
    (hi : Function.Injective F) (hf : ∀ i, Covered s u v (F i)) :
    SpaceIndependent F := by
  apply space_of_entries (positions s u v) (positions_independent s hs hm huv) hi
  intro i
  rcases hf i with h|h|⟨k,h⟩|⟨a,h,ha⟩ <;> rw [h] <;> intro j hj
  · have he : j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inl (.inl 0)), Prod.ext rfl he.symm⟩
  · have he : j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inl (.inl 1)), Prod.ext rfl he.symm⟩
  · obtain ⟨z,hz⟩ := ordinary s hl k j hj
    exact ⟨.inr (.inl z),congrArg (fun p : ℕ × ℕ ↦ (Label.ordinary p.1,p.2)) hz⟩
  · exact signed s u v a ha j hj

private def first (i : Fin 3) := i.val+2

private theorem small_ordinary (i : Fin 5) : Covered first 3 4 (.ordinary i.val) := by
  by_cases h : i.val < 2
  · have h' : i.val = 0 ∨ i.val = 1 := by omega
    exact h'.elim (fun h ↦ .inl (congrArg Label.ordinary h))
      (fun h ↦ .inr (.inl (congrArg Label.ordinary h)))
  exact .inr (.inr (.inl ⟨⟨i.val-2,by omega⟩,congrArg Label.ordinary
    (Nat.sub_add_cancel (by omega : 2 ≤ i.val)).symm⟩))

theorem through_seven : SpaceIndependent Seven.label := by
  apply spaces first (by decide) (by decide) (fun _ _ h ↦ Nat.add_lt_add_right h 2)
    (by decide : 3 < 4) Seven.label_injective
  rintro ⟨_|_,i⟩
  · exact small_ordinary i
  · exact .inr (.inr (.inr ⟨i.val,rfl,.inl (by omega)⟩))

theorem twenty_five : Algebra.trdeg (RatFunc ℂ) Seven.generated = 25 :=
  Seven.trdeg_eq_iff.mpr through_seven

def list33 : Fin 5 ⊕ Fin 7 → Label :=
  Sum.elim (fun i ↦ .ordinary i.val) (fun i ↦ .alternating i.val)

theorem count : Fintype.card (Σ i, Fin (list33 i).width) = 33 := by decide

theorem thirty_three : SpaceIndependent list33 := by
  apply spaces first (by decide) (by decide) (fun _ _ h ↦ Nat.add_lt_add_right h 2)
    (by decide : 3 < 4)
  · rintro (i|i) (j|j) h <;> simp [list33] at h ⊢ <;> exact Fin.ext h
  rintro (i|i)
  · exact small_ordinary i
  · exact .inr (.inr (.inr ⟨i.val,rfl,by omega⟩))

end
end BinomialPowerSums.CompleteMixed
