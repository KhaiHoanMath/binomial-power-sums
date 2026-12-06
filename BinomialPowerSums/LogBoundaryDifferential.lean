import BinomialPowerSums.SplitLaurentDifferential
import BinomialPowerSums.LogBoundaryEquations

/-! # The intrinsic pole-weight filtration is a filtration by subcomplexes

On the complement of a boundary, exact one-forms and logarithmic
differentials of units are closed. A wedge of such generators is still
closed. The exterior derivative of a chart coefficient adds one regular
differential, so it preserves the number of allowed logarithmic factors.
-/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
variable {K A S I : Type*} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra A S] [Algebra K S] [IsScalarTower K A S]
variable {n d : ℕ}

private theorem wedge_repeated_span (v : Fin n → Ω[S⁄K]) (x : Ω[S⁄K])
    (hx : x ∈ Submodule.span S (Set.range v)) :
    exteriorPower.ιMulti S (n+1) (Fin.cons x v) = 0 := by
  let p := Fin.cons (α := fun _ : Fin (n+1) => Ω[S⁄K]) 0 v
  have hu (y : Ω[S⁄K]) : Fin.cons y v = Function.update p 0 y := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [p]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact (exteriorPower.ιMulti S (n+1)).map_eq_zero_of_eq _ (i := 0) (j := i.succ) rfl (Fin.succ_ne_zero i).symm
  | zero => exact (exteriorPower.ιMulti S (n+1)).map_coord_zero (0 : Fin (n+1)) rfl
  | add a b _ _ ha hb => rw [hu, AlternatingMap.map_update_add, ← hu, ← hu, ha, hb, zero_add]
  | smul a b _ hb => rw [hu, AlternatingMap.map_update_smul, ← hu, hb, smul_zero]

private theorem basic_wedge_closed (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (v : Fin n → Ω[S⁄K]) (hv : ∀ i, (∃ r : S, v i = D K S r) ∨ (∃ u : Sˣ, v i = dlog u)) :
    frameExteriorD b n (exteriorPower.ιMulti S n v) = 0 := by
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
  rw [he, frameExteriorD_exact_generator b hb]
  exact wedge_repeated_span v' _ (hprod Finset.univ)

/-- Expanding generators in each slot of a wedge works also for chart
coefficients, although the exterior power itself is over the complement. -/
private theorem wedge_of_slot_spans (P : Submodule A (⋀[S]^n Ω[S⁄K])) (U : Fin n → Set Ω[S⁄K])
    (hU : ∀ a : Fin n → Ω[S⁄K], (∀ i, a i ∈ U i) → exteriorPower.ιMulti S n a ∈ P)
    (a : Fin n → Ω[S⁄K]) (ha : ∀ i, a i ∈ Submodule.span A (U i)) : exteriorPower.ιMulti S n a ∈ P := by
  have aux (J : Finset (Fin n)) : ∀ f : Fin n → Ω[S⁄K], (∀ i ∈ J, f i ∈ Submodule.span A (U i)) →
      (∀ i ∉ J, f i ∈ U i) → exteriorPower.ιMulti S n f ∈ P := by
    induction J using Finset.induction_on with
    | empty => exact fun f _ h => hU f (fun i => h i (Finset.notMem_empty _))
    | @insert i J hi ih =>
      intro f hJ hout
      have hu : ∀ (x : Ω[S⁄K]) (hx : x ∈ Submodule.span A (U i)), exteriorPower.ιMulti S n (Function.update f i x) ∈ P := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          apply ih
          · intro j hj
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simpa [Function.update_of_ne hji] using hJ j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j; simpa using hx
            · simpa [Function.update_of_ne hji] using hout j (Finset.mem_insert.not.mpr (not_or.mpr ⟨hji,hj⟩))
        | zero =>
          rw [(exteriorPower.ιMulti S n).map_coord_zero i (Function.update_self ..)]
          exact P.zero_mem
        | add a b _ _ ha hb => rw [AlternatingMap.map_update_add]; exact P.add_mem ha hb
        | smul r x _ hx =>
          rw [← IsScalarTower.algebraMap_smul S r, AlternatingMap.map_update_smul, IsScalarTower.algebraMap_smul]
          exact P.smul_mem r hx
      simpa only [Function.update_eq_self] using hu (f i) (hJ i (Finset.mem_insert_self _ _))
  exact aux Finset.univ a (fun i _ => ha i) (fun i hi => (hi (Finset.mem_univ _)).elim)

private def weightPrimitives (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : I → Sˣ) (n w : ℕ) :
    Submodule A (⋀[S]^n Ω[S⁄K]) where
  carrier := {x | ∀ r : A, frameExteriorD b n (r • x) ∈ weight (A:=A) u (n+1) w}
  zero_mem' _ := by simp
  add_mem' hx hy r := by rw [smul_add, map_add]; exact (weight u _ _).add_mem (hx r) (hy r)
  smul_mem' c x hx r := by rw [smul_smul]; exact hx (r*c)

/-- The exterior differential of a weight-w form has weight at most w. -/
theorem exteriorD_weight (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : I → Sˣ) (n w : ℕ) {x : ⋀[S]^n Ω[S⁄K]} (hx : x ∈ weight (A:=A) u n w) :
    frameExteriorD b n x ∈ weight (A:=A) u (n+1) w := by
  let R := Set.range (fun t : A => D K S (algebraMap A S t))
  let L := Set.range (fun i => dlog (K:=K) (u i))
  have h : weight (K:=K) (A:=A) u n w ≤ weightPrimitives (A:=A) b u n w := by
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
      have hd := basic_wedge_closed b hb f (fun i => by
        obtain ⟨a,ha⟩ | ⟨j,hj⟩ := hg i
        · exact Or.inl ⟨_,ha.symm⟩
        · exact Or.inr ⟨_,hj.symm⟩)
      rw [← IsScalarTower.algebraMap_smul S r, frameExteriorD_smul_wedge, hd, smul_zero, add_zero]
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

/-- Pole weights are increasing in the allowed number of logarithmic slots. -/
theorem weight_mono (u : I → Sˣ) (n : ℕ) {w v : ℕ} (hw : w ≤ v) :
    weight (K:=K) (A:=A) u n w ≤ weight u n v := by
  apply Submodule.span_mono
  rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
  exact ⟨a,J,hJ.trans hw,hl,hr,rfl⟩

/-- A filtered term as a vector space over the ground field. -/
abbrev weightSpace (u : I → Sˣ) (n w : ℕ) : Submodule K (⋀[S]^n Ω[S⁄K]) :=
  (weight (A:=A) (K:=K) u n w).restrictScalars K

/-- The differential on one filtered term, linear over the ground field. -/
def weightD (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (u : I → Sˣ) (n w : ℕ) :
    weightSpace (K:=K) (A:=A) u n w →ₗ[K] weightSpace (K:=K) (A:=A) u (n+1) w where
  toFun x := ⟨frameExteriorD b n x.val, exteriorD_weight b hb u n w x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The submodule W_w inside W_{w+1}, in fixed exterior degree. -/
def lowerWeight (u : I → Sˣ) (n w : ℕ) : Submodule K (weightSpace (A:=A) (K:=K) u n (w+1)) :=
  (weightSpace (A:=A) (K:=K) u n w).comap (weightSpace (A:=A) (K:=K) u n (w+1)).subtype

end
end BinomialPowerSums.LogBoundary
