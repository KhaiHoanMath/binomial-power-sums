import BinomialPowerSums.FaceStratumCech
import BinomialPowerSums.FaceStratumExtension

/-! # Exactness of the augmented Čech rows on the actual cubical strata

Eliminate a closed cochain in the order of the first facet of each tuple.
The cocycle identity says that a value whose first facet is the current one
restricts to zero on every earlier facet. Lift it to the ambient polar open
with all of those vanishings preserved. Subtracting the coboundary of the
chosen lifts kills the current components and preserves the earlier zeros.
-/

namespace BinomialPowerSums.FaceStratumCech
open FaceStratumDeRham RelativeTopDeRham

noncomputable section

variable {K : Type*} [Field K] {t c p k : ℕ}
variable (B : MvPolynomial (Index t c) K)

private def prepend (i : Fin (c*2)) (v : Tuple c p) (h : ∀ j, i < v j) : Tuple c (p+1) :=
  OrderEmbedding.ofStrictMono (Fin.cons i v) (Fin.strictMono_cons.mpr ⟨h,v.strictMono⟩)

private theorem prepend_zero (i : Fin (c*2)) (v : Tuple c p) (h : ∀ j, i < v j) :
    prepend i v h 0 = i := by simp [prepend]

private theorem prepend_tail (i : Fin (c*2)) (v : Tuple c p) (h : ∀ j, i < v j) :
    omitDirection (prepend i v h) 0 = v := by
  apply DFunLike.ext
  intro j
  simp [omitDirection,prepend]

private theorem faces_prepend (i : Fin (c*2)) (v : Tuple c p) (h : ∀ j, i < v j) :
    faces (prepend i v h) = insert (facet c i) (faces v) := by
  ext e
  constructor
  · rintro ⟨x,rfl⟩
    exact Fin.cases (by simp [prepend_zero]) (fun j => Set.mem_insert_of_mem _ ⟨j,by simp [prepend]⟩) x
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨0,congrArg (facet c) (prepend_zero _ _ _)⟩
    · exact ⟨j.succ,by simp [prepend]⟩

private theorem head_of_omit_succ (v : Tuple c (p+2)) (j : Fin (p+1)) :
    omitDirection v j.succ 0 = v 0 := by
  simp [omitDirection]

private def prior (i : Fin (c*2)) : Finset (Fin c × Bool) :=
  Finset.univ.filter fun e => (facet c).symm e < i

/-- On a closed cochain already zero on the earlier tuples, a component
restricts to zero on their intersections with its stratum. -/
private theorem closed_vanishes_on_prior (i : Fin (c*2)) (a : Cochain B (p+1) k)
    (ha : δ B (p+1) k a = 0) (hz : ∀ v : Tuple c (p+1), v 0 < i → a v = 0)
    (v : Tuple c (p+1)) (hv : v 0 = i) (e : Fin c × Bool) (he : e ∈ prior i) :
    restrict B (Set.subset_insert e (faces v)) k (a v) = 0 := by
  let j := (facet c).symm e
  have hj : j < i := (Finset.mem_filter.mp he).2
  have hbefore (l : Fin (p+1)) : j < v l := (hj.trans_le (hv ▸ v.monotone (Fin.zero_le l)))
  let w := prepend j v hbefore
  have hδ : δ B (p+1) k a w = 0 := congrFun ha w
  rw [δ_apply, Fin.sum_univ_succ] at hδ
  have hz' (l : Fin (p+1)) : a (omitDirection w l.succ) = 0 :=
    hz _ (by rw [head_of_omit_succ]; exact (prepend_zero _ _ _).symm ▸ hj)
  simp only [hz', map_zero, smul_zero, Finset.sum_const_zero, Fin.val_zero, pow_zero,
    one_smul, add_zero] at hδ
  obtain ⟨u,hu⟩ := pullback_surjective B (faces v) k (a v)
  have hta : a (omitDirection w 0) = pullback B (faces (omitDirection w 0)) k u := by
    rw [show omitDirection w 0 = v from prepend_tail ..,hu]
  rw [hta,restrict_pullback] at hδ
  rw [← hu, restrict_pullback]
  have hfaces : faces w = insert e (faces v) := by
    rw [show faces w = _ from faces_prepend j v hbefore, Equiv.apply_symm_apply]
  rwa [hfaces] at hδ


private theorem prepend_omit {i : Fin (c*2)} (v : Tuple c (p+1)) (h₀ : v 0 = i)
    (h : ∀ j, i < (omitDirection v 0) j) : prepend i (omitDirection v 0) h = v := by
  apply DFunLike.ext
  intro j
  refine Fin.cases ((prepend_zero ..).trans h₀.symm) (fun l => ?_) j
  simp [prepend,omitDirection]

/-- One elimination step. The correcting cochain vanishes on earlier tuples,
and its coboundary agrees with the prescribed cocycle through the current facet. -/
private theorem eliminate (i : Fin (c*2)) (a : Cochain B (p+1) k)
    (ha : δ B (p+1) k a = 0) (hz : ∀ v : Tuple c (p+1), v 0 < i → a v = 0) :
    ∃ g : Cochain B p k, ∀ v : Tuple c (p+1), v 0 ≤ i → δ B p k g v = a v := by
  classical
  have lift (w : Tuple c p) (h : ∀ j, i < w j) :
      ∃ u : CoordinateForm (t+c) k (OpenRing B),
        pullback B (faces (prepend i w h)) k u = a (prepend i w h) ∧
          ∀ e ∈ prior i, pullback B {e} k u = 0 := by
    let v := prepend i w h
    have h₀ : v 0 = i := prepend_zero ..
    apply FaceStratumExtension.lift_form_set
    · intro e he
      rintro ⟨j,rfl⟩
      have hl := (Finset.mem_filter.mp he).2
      rw [Equiv.symm_apply_apply] at hl
      exact hl.not_ge (h₀.ge.trans (v.monotone (Fin.zero_le j)))
    · exact closed_vanishes_on_prior B i a ha hz v h₀
  choose rep hrep hzero using lift
  let g (w : Tuple c p) : Form B (faces w) k :=
    if h : ∀ j, i < w j then pullback B (faces w) k (rep w h) else 0
  refine ⟨g,?_⟩
  intro v hv
  have hz' (j : Fin p) : g (omitDirection v j.succ) = 0 := by
    have : NeZero p := ⟨by have := j.isLt; omega⟩
    have hhead : omitDirection v j.succ 0 = v 0 := by simp [omitDirection]
    exact dif_neg (fun h => hv.not_gt (hhead ▸ h 0))
  rw [δ_apply, Fin.sum_univ_succ]
  simp only [hz', map_zero, smul_zero, Finset.sum_const_zero, Fin.val_zero, pow_zero, one_smul, add_zero]
  let w := omitDirection v 0
  by_cases h : ∀ j, i < w j
  · have hg : g w = pullback B (faces w) k (rep w h) := dif_pos h
    rw [hg, restrict_pullback]
    by_cases heq : v 0 = i
    · have he := hrep w h
      rwa [prepend_omit v heq h] at he
    · have he : facet c (v 0) ∈ prior i := by
        simpa [prior] using lt_of_le_of_ne hv heq
      have hs : {facet c (v 0)} ⊆ faces v := Set.singleton_subset_iff.mpr ⟨0,rfl⟩
      have hscan := congrArg (restrict B hs k) (hzero w h _ he)
      rw [restrict_pullback, map_zero] at hscan
      exact hscan.trans (hz v (lt_of_le_of_ne hv heq)).symm
  · have hg : g w = 0 := dif_neg h
    rw [hg, map_zero]
    apply Eq.symm
    apply hz v
    apply lt_of_le_of_ne hv
    rintro rfl
    apply h
    intro j
    change v 0 < v ((0 : Fin (p+1)).succAbove j)
    exact v.strictMono (by simp)

/-- Every cocycle in positive Čech degree is the coboundary of a cochain on
the actual preceding strata. This includes every polar denominator and every
de Rham degree, also when some intersections are empty. -/
theorem exact_rows (p k : ℕ) : Function.Exact (δ B p k) (δ B (p+1) k) := by
  intro a
  constructor
  · intro ha
    have partialLift (m : ℕ) : ∃ g : Cochain B p k,
        ∀ v : Tuple c (p+1), (v 0).val < m → δ B p k g v = a v := by
      induction m with
      | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ m ih =>
        obtain ⟨g,hg⟩ := ih
        by_cases hm : m < c*2
        · let i : Fin (c*2) := ⟨m,hm⟩
          let r := a - δ B p k g
          have hr : δ B (p+1) k r = 0 := by simp [r,ha,δ_squared]
          have hr₀ (v : Tuple c (p+1)) (h : v 0 < i) : r v = 0 := sub_eq_zero.mpr (hg v h).symm
          obtain ⟨q,hq⟩ := eliminate B i r hr hr₀
          refine ⟨g+q,?_⟩
          intro v hv
          have hi : v 0 ≤ i := Nat.le_of_lt_succ hv
          rw [map_add, Pi.add_apply, hq v hi]
          change δ B p k g v + (a v - δ B p k g v) = a v
          abel
        · exact ⟨g,fun v _ => hg v (lt_of_lt_of_le (v 0).isLt (Nat.le_of_not_lt hm))⟩
    obtain ⟨g,hg⟩ := partialLift (c*2)
    exact ⟨g,funext fun v => hg v (v 0).isLt⟩
  · rintro ⟨g,rfl⟩
    exact δ_squared B p k g

private theorem opposite_of_fst_eq {x y : Fin c × Bool} (h : x.1 = y.1) (hne : x ≠ y)
    {E : Set (Fin c × Bool)} (hx : x ∈ E) (hy : y ∈ E) :
    ∃ j, (j,false) ∈ E ∧ (j,true) ∈ E := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨d,e⟩
  change a = d at h
  subst d
  cases b <;> cases e <;> simp_all <;> exact ⟨_,by assumption,by assumption⟩

/-- Rows strictly above the dimension of the cube vanish, including tuples
which are formally present in the ordered nerve but have empty intersection. -/
theorem eq_zero_of_large_codimension {p k : ℕ} (h : c < p) (a : Cochain B p k) : a = 0 := by
  funext s w
  let f : Fin p → Fin c := fun i => (facet c (s i)).1
  have hn : ¬ Function.Injective f := by
    intro hi
    exact h.not_ge (by simpa using Fintype.card_le_of_injective f hi)
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨i,j,he,hn⟩ := hn
  have hs : facet c (s i) ≠ facet c (s j) :=
    fun e => hn (s.injective ((facet c).injective e))
  obtain ⟨d,h₀,h₁⟩ := opposite_of_fst_eq he hs
    (E := faces s) ⟨i,rfl⟩ ⟨j,rfl⟩
  have := FaceStratumExtension.subsingleton_face_conflict B h₀ h₁
  exact Subsingleton.elim _ _

/-- The last nonzero horizontal row is the target of a surjective differential. -/
theorem top_δ_surjective (B : MvPolynomial (Index t (c+1)) K) (k : ℕ) :
    Function.Surjective (δ B c k) := by
  intro a
  apply (exact_rows B c k a).mp
  exact eq_zero_of_large_codimension B (Nat.lt_succ_self _) _

end
end BinomialPowerSums.FaceStratumCech
