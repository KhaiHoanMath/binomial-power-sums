import BinomialPowerSums.CrossingResidueComplex

/-! # Normal-first logarithmic wedges

Fix p ordered logarithmic covectors. Wedge them on the left of the
pullback of a regular q-form. This produces a well-defined class in
weight p, unchanged when regular covectors are added to the p factors. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
variable {p q w : ℕ}

section Exterior
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

omit [AddCommGroup M] in
private theorem append_update [DecidableEq (Fin q)] (a : Fin p → M) (v : Fin q → M) (j : Fin q) (z : M) :
    Fin.append a (Function.update v j z) = Function.update (Fin.append a v) (Fin.natAdd p j) z := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have h : Fin.castAdd q i ≠ Fin.natAdd p j := by
      intro e
      have h' : i.val = p+j.val := congrArg Fin.val e
      omega
    rw [Function.update_of_ne h,Fin.append_left,Fin.append_left]
  | right i =>
    by_cases h : i=j
    · subst i
      simp
    · have he : Fin.natAdd p i ≠ Fin.natAdd p j :=
        fun h' => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h')))
      rw [Function.update_of_ne he,Fin.append_right,Fin.append_right,Function.update_of_ne h]

private def prependAlt (a : Fin p → M) (q : ℕ) : M [⋀^Fin q]→ₗ[R] (⋀[R]^(p+q) M) where
  toFun v := exteriorPower.ιMulti R (p+q) (Fin.append a v)
  map_update_add' v i x y := by
    simp only [append_update,AlternatingMap.map_update_add]
  map_update_smul' v i r x := by
    simp only [append_update,AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' v i j h hij := by
    apply (exteriorPower.ιMulti R (p+q)).map_eq_zero_of_eq _ (i:=Fin.natAdd p i) (j:=Fin.natAdd p j)
    · rw [Fin.append_right,Fin.append_right,h]
    · exact fun h' => hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h')))

/-- Exterior product with a fixed ordered family, inserted first. -/
def prepend (R : Type*) [CommRing R] [Module R M] (a : Fin p → M) (q : ℕ) :
    (⋀[R]^q M) →ₗ[R] ⋀[R]^(p+q) M :=
  exteriorPower.alternatingMapLinearEquiv (prependAlt a q)

theorem prepend_wedge (a : Fin p → M) (v : Fin q → M) :
    prepend R a q (exteriorPower.ιMulti R q v) =
      exteriorPower.ιMulti R (p+q) (Fin.append a v) := by
  rw [prepend,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end Exterior

variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]
variable (u : J → Sˣ) (a : Fin p → Ω[S⁄K])

/-- Wedge after restriction of ordinary forms to the open complement. -/
def normalWedge (q : ℕ) : (⋀[A]^q Ω[A⁄K]) →ₗ[A] ⋀[S]^(p+q) Ω[S⁄K] :=
  ((prepend S a q).restrictScalars A).comp (exteriorPullback K A S q)

theorem normalWedge_wedge (v : Fin q → Ω[A⁄K]) :
    normalWedge a q (exteriorPower.ιMulti A q v) =
      exteriorPower.ιMulti S (p+q) (Fin.append a (fun i => map K K A S (v i))) := by
  change prepend S a q (exteriorPullback K A S _ _) = _
  rw [exteriorPullback_wedge,prepend_wedge]

/-- Positions of the p normal slots in a normal-first wedge. -/
def initialSlots (p q : ℕ) : Finset (Fin (p+q)) :=
  Finset.univ.map (Fin.castAddEmb q)

theorem initialSlots_card : (initialSlots p q).card = p := by simp [initialSlots]

theorem castAdd_mem_initialSlots (i : Fin p) : Fin.castAdd q i ∈ initialSlots p q :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem natAdd_notMem_initialSlots (i : Fin q) : Fin.natAdd p i ∉ initialSlots p q := by
  intro h
  obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
  have he : j.val = p+i.val := congrArg Fin.val e
  omega

theorem normalWedge_mem (ha : ∀ i, a i ∈ logOne (A:=A) u) (η : ⋀[A]^q Ω[A⁄K]) :
    normalWedge a q η ∈ weight (A:=A) u (p+q) p := by
  have h : η ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A q (M:=Ω[A⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,rfl⟩ := hz
    rw [normalWedge_wedge]
    apply Submodule.subset_span
    refine ⟨_,initialSlots p q,initialSlots_card.le,?_,?_,rfl⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      rw [Fin.coe_castAddEmb,Fin.append_left]
      exact ha _
    · intro j hj
      induction j using Fin.addCases with
      | left i => exact (hj (castAdd_mem_initialSlots i)).elim
      | right i => rw [Fin.append_right]; exact CartierLogLocalization.map_form_regular _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end
end BinomialPowerSums.CrossingResidue
