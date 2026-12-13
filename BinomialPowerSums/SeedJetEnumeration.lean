import BinomialPowerSums.SeedJetBounds
import BinomialPowerSums.CompanionJetsGlobal

/-! # Initial derivatives for an arbitrary enumeration

For the actual relative transcendence degrees, the finite initial
derivative theorem extends to every enumeration of the companions.
The order can have gaps. A prefix ending at any natural number has
the same predecessor fields as in the full enumeration. Every element
of the full field belongs to one such prefix, so the initial jets
are maximal even when the transcendence degree is infinite.
-/

namespace BinomialPowerSums.CompanionJets
open Set IntermediateField
open scoped LaurentSeries RatFunc
noncomputable section

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {y : ι → ℕ → L} {ord s : ι → ℕ}

theorem Increments.enumerated_basis [CharZero L] (h : Increments K y ord s)
    (D : Derivation ℤ L L) (hinj : Function.Injective ord)
    (hK : StableBase K D) (hy : ∀ i k, D (y i k) = y i (k+1)) :
    IsTranscendenceBasis K (initialTuple K y s) := by
  classical
  let A := IntermediateField.adjoin K (rows y univ)
  let P (n : ℕ) := {i : ι // ord i < n}
  let u (n : ℕ) (i : P n) := y i.val
  let B (n : ℕ) := IntermediateField.adjoin K (rows (u n) univ)
  have hmono : Monotone B := by
    intro n m hnm
    apply IntermediateField.adjoin.mono
    rintro _ ⟨i,_,k,rfl⟩
    exact ⟨⟨i.val,i.property.trans_le hnm⟩,mem_univ _,k,rfl⟩
  have hcover : ∀ x ∈ A, ∃ n, x ∈ B n := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,_,k,rfl⟩ := hx
      exact ⟨ord i+1, IntermediateField.subset_adjoin _ _
        ⟨⟨i, Nat.lt_succ_self _⟩, mem_univ _, k, rfl⟩⟩
    | algebraMap a => exact ⟨0, (B 0).algebraMap_mem a⟩
    | inv x _ ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n, (B n).inv_mem hn⟩
    | add x y _ _ hx hy =>
      obtain ⟨m,hm⟩ := hx
      obtain ⟨n,hn⟩ := hy
      exact ⟨max m n, (B _).add_mem (hmono (le_max_left ..) hm) (hmono (le_max_right ..) hn)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m,hm⟩ := hx
      obtain ⟨n,hn⟩ := hy
      exact ⟨max m n, (B _).mul_mem (hmono (le_max_left ..) hm) (hmono (le_max_right ..) hn)⟩
  let J (n : ℕ) := Σ i : P n, Fin (s i.val)
  let e (n : ℕ) (j : J n) : Σ i, Fin (s i) := ⟨j.1.val,j.2⟩
  have he (n) : Function.Injective (e n) := by
    rintro ⟨⟨i,hi⟩,k⟩ ⟨⟨j,hj⟩,l⟩ h
    change (⟨i,k⟩ : Σ i, Fin (s i)) = ⟨j,l⟩ at h
    cases h
    rfl
  have hi : AlgebraicIndependent K (initialTuple K y s) :=
    AlgebraicIndependent.of_comp A.val (h.independent D hinj hK hy)
  refine basis_of_local A B J (initialTuple K y s)
    (fun n ↦ initialTuple K (u n) (fun i ↦ s i.val)) hi ?_ e he (fun _ _ ↦ rfl) hcover
  intro n
  let o (i : P n) := ord i.val
  have ho : Function.Injective o := fun _ _ h ↦ Subtype.ext (hinj h)
  let : Fintype (P n) := Fintype.ofInjective (fun i : P n ↦ (⟨o i,i.property⟩ : Fin n))
    (fun _ _ h ↦ ho (congrArg Fin.val h))
  have heq (i : P n) : previous K (u n) o i = previous K y ord i.val := by
    unfold previous
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,k,hk⟩
      exact ⟨j.val,hj,k,hk⟩
    · rintro ⟨j,hj,k,hk⟩
      have hlt : ord j < ord i.val := hj
      exact ⟨⟨j,hlt.trans i.property⟩,hlt,k,hk⟩
  have ht : Increments K (u n) o (fun i ↦ s i.val) := by
    intro i
    rw [heq]
    exact h i.val
  exact ht.basis D ho hK (fun i ↦ hy i.val)

local instance : CharZero (LaurentSeries ℂ) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective

/-- No finiteness restriction on the labels. The lengths here are actual
relative degrees. Identifying them numerically is a separate question. -/
theorem relative_basis (t : Set Label) (ord : CompanionIndex t → ℕ)
    (hinj : Function.Injective ord) :
    IsTranscendenceBasis (RatFunc ℂ)
      (initialTuple (RatFunc ℂ) derivatives (relativeDepth ord)) :=
  (relativeDepth_increments ord).enumerated_basis laurentD hinj stable_ratfunc
    (fun _ k ↦ laurentD_jet _ k)

end
end BinomialPowerSums.CompanionJets
