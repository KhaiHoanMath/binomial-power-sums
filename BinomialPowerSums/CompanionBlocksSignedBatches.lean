import BinomialPowerSums.CompanionBlocksSignedExtension
import BinomialPowerSums.SignedPrescribedSextic

/-!
# Arbitrary successive finite blocks of signed exponents

A threshold depending on the length and maximum of the old tuple and
the length of the new one suffices. No spacing is required *within*
a block. A sequence of blocks of arbitrary positive lengths starting
with at most six terms is admissible when each new block starts above
the corresponding threshold.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension

open SignedHarmonicDigits
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem uniform_extend (m M n : ℕ) :
    ∃ N : ℕ,∀ s : Fin m → ℕ,(∀ i,s i ≤ M) →
      LinearIndependent ℚ (fun i => halfReduced (s i)) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
        LinearIndependent ℚ (fun z : Fin m ⊕ Fin n => halfReduced (Sum.elim s t z)) := by
  classical
  let A := Fin m → Fin (M+1)
  have h (a : A) : ∃ N : ℕ,
      LinearIndependent ℚ (fun i => halfReduced (a i).val) →
      ∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
        LinearIndependent ℚ (fun z : Fin m ⊕ Fin n =>
          halfReduced (Sum.elim (fun i => (a i).val) t z)) := by
    by_cases ha : LinearIndependent ℚ (fun i => halfReduced (a i).val)
    · obtain ⟨N,hN⟩ := extend (fun i => (a i).val) ha n
      exact ⟨N,fun _ => hN⟩
    · exact ⟨0,fun hl => (ha hl).elim⟩
  choose f hf using h
  refine ⟨Finset.univ.sup f,?_⟩
  intro s hs hl t ht hN
  let a : A := fun i => ⟨s i,Nat.lt_succ_of_le (hs i)⟩
  exact hf a hl t ht (fun i => (Finset.le_sup (f:=f) (Finset.mem_univ a)).trans (hN i))

/-- The cutoff is for the shifted signed parameter (exponent minus one). -/
def cutoff (m M n : ℕ) : ℕ := (uniform_extend m M n).choose

/-- The first `b 0` exponents are free. Each subsequent block begins
above the cutoff for the preceding prefix and the next block length. -/
def Spacing (b e : ℕ → ℕ) : Prop :=
  ∀ k,cutoff (b k) (e (b k-1)) (b (k+1)-b k) < e (b k)

/-- Independence of the signed velocities up to every block boundary. -/
theorem prefixes (b e : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hmin : ∀ i,4 ≤ e i) (hgap : Spacing b e) (k : ℕ) :
    LinearIndependent ℚ (fun i : Fin (b k) => halfReduced (e i.val-1)) := by
  have hs : StrictMono (fun i => e i-1) := by
    intro i j hij
    have := he hij
    have := hmin i
    dsimp
    omega
  induction k with
  | zero =>
    apply SignedPrescribed.reduced_at_most_six hfirst (fun i => e i.val-1)
    · exact hs.injective.comp Fin.val_injective
    · intro i
      have := hmin i.val
      omega
  | succ k ih =>
    let m := b k
    let n := b (k+1)-b k
    let s : Fin m → ℕ := fun i => e i.val-1
    let t : Fin n → ℕ := fun i => e (m+i.val)-1
    have hbound (i : Fin m) : s i ≤ e (b k-1) := by
      have h : i.val < b k := i.isLt
      exact (Nat.sub_le _ _).trans (he.monotone (by omega))
    have ht : StrictMono t := by
      intro i j hij
      exact hs (Nat.add_lt_add_left hij m)
    have hN (i : Fin n) : cutoff m (e (b k-1)) n ≤ t i := by
      have hlo : e (b k) ≤ e (m+i.val) := he.monotone (Nat.le_add_right _ _)
      have hcut : cutoff m (e (b k-1)) n < e (b k) := hgap k
      dsimp only [t]
      omega
    have h := (uniform_extend m (e (b k-1)) n).choose_spec s hbound ih t ht hN
    have hmn : m+n=b (k+1) := Nat.add_sub_of_le (hb.monotone (Nat.le_succ k))
    let E : Fin m ⊕ Fin n ≃ Fin (b (k+1)) := finSumFinEquiv.trans (finCongr hmn)
    apply (linearIndependent_equiv E).mp
    have heq : (fun i : Fin (b (k+1)) => halfReduced (e i.val-1)) ∘ E =
        (fun z : Fin m ⊕ Fin n => halfReduced (Sum.elim s t z)) := by
      funext z
      cases z <;> simp [E,s,t]
    rw [heq]
    exact h

theorem independent (b e : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hmin : ∀ i,4 ≤ e i) (hgap : Spacing b e) :
    LinearIndependent ℚ (fun i => halfReduced (e i-1)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let k := s.sup id+1
  have hlt (i : s) : i.val < b k := by
    have h : i.val ≤ s.sup id := Finset.le_sup (f:=id) i.property
    exact lt_of_lt_of_le (Nat.lt_succ_of_le h) (hb.id_le k)
  let a : s → Fin (b k) := fun i => ⟨i.val,hlt i⟩
  have ha : Function.Injective a := fun i j hij => Subtype.ext (congrArg Fin.val hij)
  exact (prefixes b e hb hfirst he hmin hgap k).comp a ha

/-- Prescribe the first block exactly and an arbitrary infinite set of
allowed choices at each later position. The spacing conditions are
simultaneously attainable for every increasing boundary sequence. -/
theorem realize (b : ℕ → ℕ) (hb : StrictMono b) (hb0 : 0 < b 0)
    (a : Fin (b 0) → ℕ) (ha : StrictMono a) (hmin : ∀ i,4 ≤ a i)
    (T : ℕ → Set ℕ) (hT : ∀ n,(T n).Infinite) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ (∀ i,4 ≤ e i) ∧ Spacing b e ∧
      (∀ i : Fin (b 0),e i.val=a i) ∧ ∀ n,b 0 ≤ n → e n ∈ T n := by
  classical
  have hx (n N : ℕ) : ∃ x ∈ T n,N < x := (hT n).exists_gt N
  choose nextVal hmem hgt using hx
  let length : ℕ → ℕ := fun m => b (Function.invFun b m+1)-m
  let bound : ℕ → ℕ → ℕ := fun n x => max x (cutoff n x (length n))
  let step : ℕ → ℕ → ℕ := fun n x =>
    if h : n+1 < b 0 then a ⟨n+1,h⟩ else nextVal (n+1) (bound (n+1) x)
  let e : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (a ⟨0,hb0⟩) step
  have hstep (n : ℕ) : e (n+1)=step n (e n) := rfl
  have hinit (n : ℕ) (hn : n < b 0) : e n=a ⟨n,hn⟩ := by
    cases n with
    | zero => rfl
    | succ n => rw [hstep]; exact dif_pos hn
  have hlater (n : ℕ) (hn : b 0 ≤ n+1) :
      e (n+1) ∈ T (n+1) ∧ bound (n+1) (e n) < e (n+1) := by
    rw [hstep,show step n (e n)=nextVal (n+1) (bound (n+1) (e n)) from dif_neg (not_lt.mpr hn)]
    exact ⟨hmem _ _,hgt _ _⟩
  have hm : StrictMono e := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n+1 < b 0
    · rw [hinit n (by omega),hinit _ hn]
      exact ha (show (⟨n,_⟩ : Fin (b 0)) < ⟨n+1,hn⟩ from Nat.lt_succ_self n)
    · exact lt_of_le_of_lt (le_max_left _ _) (hlater n (le_of_not_gt hn)).2
  refine ⟨e,hm,fun i => (hmin ⟨0,hb0⟩).trans (hm.monotone (Nat.zero_le i)),
    ?_,fun i => hinit i.val i.isLt,?_⟩
  · intro k
    have hlen : length (b k)=b (k+1)-b k := by
      simp only [length,Function.leftInverse_invFun hb.injective k]
    have hk := hb.monotone (Nat.zero_le k)
    have h := (hlater (b k-1) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b k)] at h
    rw [← hlen]
    exact lt_of_le_of_lt (le_max_right _ _) h
  · rintro (_|n) hn
    · omega
    · exact (hlater n hn).1

end
end BinomialPowerSums.Coincident.CompanionBlocks.SignedExtension
