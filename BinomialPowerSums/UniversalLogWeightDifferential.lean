import BinomialPowerSums.LogBoundaryDifferential
import BinomialPowerSums.CartierResidueEquation
import BinomialPowerSums.UniversalDeRhamSheaf

/-! # The universal differential preserves the intrinsic pole filtration
The calculation works without a basis of differentials. A logarithmic wedge
is a scalar multiple of a wedge of exact forms. Differentiating the inverse
units in this scalar repeats one of the factors and gives zero.
-/
namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential CartierFrameResidue
open scoped ExteriorAlgebra Classical
universe u
variable {K A S I : Type u} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
variable {n : ℕ}

private theorem exactWedge (c : S) (v : Fin n → S) :
    deRhamDifferential (A := K) n (c • exteriorPower.ιMulti S n (fun i => D K S (v i))) =
      exteriorPower.ιMulti S (n+1) (Fin.cons (D K S c) (fun i => D K S (v i))) := by
  refine (deRhamDifferential_smul_ιMulti_D (A := K) n (Fin.cons c v)).trans ?_
  apply congrArg (exteriorPower.ιMulti S (n+1))
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem weightedWedge (z : S) (v : Fin n → Ω[S⁄K])
    (hv : ∀ i, (∃ r : S, v i = D K S r) ∨ (∃ u : Sˣ, v i = dlog u)) :
    deRhamDifferential (A := K) n (z • exteriorPower.ιMulti S n v) =
      exteriorPower.ιMulti S (n+1) (Fin.cons (D K S z) v) := by
  have hgen (i : Fin n) : ∃ r c : S, v i = c • D K S r ∧ D K S c ∈ Submodule.span S {D K S r} := by
    obtain ⟨r,hr⟩ | ⟨u,hu⟩ := hv i
    · exact ⟨r,1,by simpa using hr,by simp⟩
    · refine ⟨u,↑u⁻¹,hu,?_⟩
      rw [(D K S).leibniz_of_mul_eq_one (show (↑u⁻¹ : S) * (u : S) = 1 from u.inv_val)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  choose r c hv' hc using hgen
  let v' := fun i => D K S (r i)
  let P := Submodule.span S (Set.range v')
  have hc' (i : Fin n) : D K S (c i) ∈ P :=
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨i,rfl⟩)) : Submodule.span S {D K S (r i)} ≤ P) (hc i)
  have hprod (J : Finset (Fin n)) : D K S (∏ i ∈ J, c i) ∈ P := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz]
      exact P.add_mem (P.smul_mem _ ih) (P.smul_mem _ (hc' i))
  have he : exteriorPower.ιMulti S n v = (∏ i, c i) • exteriorPower.ιMulti S n v' := by
    rw [← AlternatingMap.map_smul_univ]
    exact congrArg (exteriorPower.ιMulti S n) (funext hv')

  let a := ∏ i, c i
  let e := exteriorPower.ιMulti S n v'
  have hzero : wedgeOne n (D K S a) e = 0 := by
    rw [wedgeOne_wedge]
    exact wedge_repeated_span v' _ (hprod Finset.univ)
  rw [← wedgeOne_wedge, he, smul_smul, exactWedge, ← wedgeOne_wedge, Derivation.leibniz]
  change wedgeOne n (z • D K S a + a • D K S z) e = wedgeOne n (D K S z) (a • e)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hzero, smul_zero, zero_add]

private def universalPrimitives (u : I → Sˣ) (n w : ℕ) :
    Submodule A (⋀[S]^n Ω[S⁄K]) where
  carrier := {x | ∀ r : A, deRhamDifferential (A := K) n (r • x) ∈ weight (A:=A) u (n+1) w}
  zero_mem' _ := by simp
  add_mem' hx hy r := by rw [smul_add, map_add]; exact (weight u _ _).add_mem (hx r) (hy r)
  smul_mem' c x hx r := by rw [smul_smul]; exact hx (r*c)

/-- The exterior differential of a weight-w form has weight at most w. -/
theorem universalD_weight
    (u : I → Sˣ) (n w : ℕ) {x : ⋀[S]^n Ω[S⁄K]} (hx : x ∈ weight (A:=A) u n w) :
    deRhamDifferential (A := K) n x ∈ weight (A:=A) u (n+1) w := by
  let R := Set.range (fun t : A => D K S (algebraMap A S t))
  let L := Set.range (fun i => dlog (K:=K) (u i))
  have h : weight (K:=K) (A:=A) u n w ≤ universalPrimitives (A:=A) u n w := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
    let U := fun i => if i ∈ J then R ∪ L else R
    apply wedge_of_slot_spans _ U _ a
    · intro i
      by_cases hi : i ∈ J
      · simpa [U, hi, Submodule.span_union, R, L, regularOne, logOne] using hl i hi
      · simpa [U, hi, R, regularOne] using hr i hi
    · intro f hf r
      have hg (i) : f i ∈ R ∪ L := by
        by_cases hi : i ∈ J
        · simpa [U,hi] using hf i
        · exact Or.inl (by simpa [U,hi] using hf i)
      have hd := weightedWedge (algebraMap A S r) f (fun i => by
        obtain ⟨a,ha⟩ | ⟨j,hj⟩ := hg i
        · exact Or.inl ⟨_,ha.symm⟩
        · exact Or.inr ⟨_,hj.symm⟩)
      rw [← IsScalarTower.algebraMap_smul S r, hd]
      apply Submodule.subset_span
      refine ⟨_, J.map (Fin.succEmb n), (Finset.card_map _).trans_le hJ, ?_, ?_, rfl⟩
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨a,ha⟩ | ⟨t,ht⟩ := hg i
        · exact (le_sup_left : regularOne (A:=A) (K:=K) (S:=S) ≤ logOne u) (Submodule.subset_span ⟨a,ha⟩)
        · exact (le_sup_right : _ ≤ logOne (A:=A) u) (Submodule.subset_span ⟨t,ht⟩)
      · intro j hj
        induction j using Fin.cases with
        | zero => exact Submodule.subset_span ⟨r,rfl⟩
        | succ i =>
          have hi : i ∉ J := fun h => hj (Finset.mem_map.mpr ⟨i,h,rfl⟩)
          exact Submodule.subset_span (by simpa [U,hi,R] using hf i)
  simpa only [one_smul] using h hx (1:A)

end
end BinomialPowerSums.LogBoundary
