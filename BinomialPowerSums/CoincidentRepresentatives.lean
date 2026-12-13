import BinomialPowerSums.CoincidentLinearIndependence
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Arbitrary rational representatives and finite prefixes

The unrestricted linear independence of canonical companions passes to
any rational bases of the corresponding solution germs. The representatives
may have arbitrary finite initial segments. Adding the constant function
keeps the polynomial corrections inside the same linear span.
-/

namespace BinomialPowerSums.Coincident
open Finset Set Filter PowerSeries CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- A finite independent family in the span of an equally long family
forces the latter family to be independent. -/
theorem independent_of_mem_span {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Fintype ι] {x y : ι → V} (hx : LinearIndependent K x)
    (hxy : ∀ i, x i ∈ Submodule.span K (Set.range y)) : LinearIndependent K y := by
  let A := Submodule.span K (Set.range y)
  let x' : ι → A := fun i => ⟨x i,hxy i⟩
  let : Module.Finite K A := Module.Finite.span_of_finite K (Set.finite_range y)
  have hx' : LinearIndependent K x' := LinearIndependent.of_comp A.subtype hx
  exact linearIndependent_iff_card_le_finrank_span.mpr hx'.fintype_card_le_finrank

/-- A rational change of basis of germs gives a linear expression in
representative series and the constant `1` over `C(z)`. -/
theorem series_mem_span_of_germs {ι : Type*} [Fintype ι] {u : ℕ → ℚ}
    {v : ι → ℕ → ℚ} (h : (u : SequenceGerm) ∈
      Submodule.span ℚ (Set.range fun i => (v i : SequenceGerm)))
    (A : Submodule (RatFunc ℂ) (LaurentSeries ℂ)) (h1 : (1 : LaurentSeries ℂ) ∈ A)
    (hv : ∀ i, series (v i) ∈ A) : series u ∈ A := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  let w : ℕ → ℚ := ∑ i, c i • v i
  have hw : u =ᶠ[atTop] w := by
    apply Germ.coe_eq.mp
    change (u : SequenceGerm) = Germ.coeRingHom atTop (R := ℚ) w
    unfold w
    rw [map_sum]
    exact hc.symm
  obtain ⟨p,hp⟩ := series_sub_of_eventuallyEq hw
  have hw' : series w = ∑ i, (Polynomial.C (c i : ℂ) : RatFunc ℂ) • series (v i) := by
    have he : (mk fun n => (w n : ℂ)) =
        ∑ i, C (c i : ℂ) * (mk fun n => (v i n : ℂ)) := by
      ext n
      simp [w,Finset.sum_apply,coeff_C_mul]
    unfold series
    rw [he]
    change (HahnSeries.ofPowerSeries ℤ ℂ) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,← RatFunc.coe_coe,Polynomial.coe_C,map_mul]
  rw [sub_eq_iff_eq_add.mp hp,hw']
  apply A.add_mem
  · simpa only [Algebra.smul_def,mul_one] using A.smul_mem (p : RatFunc ℂ) h1
  · exact A.sum_mem fun i _ => A.smul_mem _ (hv i)

/-- The representatives attached to a finite family of labels, with `1`. -/
def representativeTuple {ι : Type*} (F : ι → Label)
    (U : ∀ i, Fin (F i).width → ℕ → ℚ) :
    Option (Σ i, Fin (F i).width) → LaurentSeries ℂ
  | none => 1
  | some i => series (U i.1 i.2)

/-- At finitely many distinct exponents, spanning the canonical rational
germs suffices; no specific basis or finite initial segment is prescribed. -/
theorem finite_representatives {ι : Type*} [Fintype ι]
    (F : ι → Label) (hF : Function.Injective F)
    (U : ∀ i, Fin (F i).width → ℕ → ℚ)
    (hspan : ∀ i j, ((F i).companion j : SequenceGerm) ∈
      Submodule.span ℚ (Set.range fun k => (U i k : SequenceGerm))) :
    LinearIndependent (RatFunc ℂ) (representativeTuple F U) := by
  classical
  let I : (Σ i, Fin (F i).width) → Index := fun i => ⟨F i.1,i.2⟩
  have hI : Function.Injective I := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hi := hF (congrArg Sigma.fst h)
    dsimp only [I] at hi
    subst i'
    simpa only [I,Sigma.mk.inj_iff,heq_eq_eq,true_and] using h
  apply independent_of_mem_span (finite_with_one I hI)
  intro o
  let A := Submodule.span (RatFunc ℂ) (Set.range (representativeTuple F U))
  have h1 : (1 : LaurentSeries ℂ) ∈ A :=
    Submodule.subset_span (Set.mem_range_self (f := representativeTuple F U) none)
  cases o with
  | none => exact h1
  | some i =>
    apply series_mem_span_of_germs (hspan i.1 i.2) A h1
    intro k
    exact Submodule.subset_span (Set.mem_range_self (f := representativeTuple F U) (some ⟨i.1,k⟩))

/-- Arbitrary representatives at all labels simultaneously. Only the
rational germ spanning property is required. There is no multiplicity bound
on coincident companion indices and no uniform bound on finite prefixes. -/
theorem all_representatives (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hspan : ∀ f j, (f.companion j : SequenceGerm) ∈
      Submodule.span ℚ (Set.range fun k => (U f k : SequenceGerm))) :
    LinearIndependent (RatFunc ℂ) (representativeTuple id U) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let t : Finset Label := s.biUnion (fun o => o.elim ∅ (fun i => {i.1}))
  have ht (i : Index) (hi : some i ∈ s) : i.1 ∈ t :=
    mem_biUnion.mpr ⟨some i,hi,by simp⟩
  let S := Σ f : t, Fin f.val.width
  let project (i : S) : Index := ⟨i.1.val,i.2⟩
  let e (a : s) : Option S := match h : a.val with
    | none => none
    | some i => some ⟨⟨i.1,ht i (h ▸ a.property)⟩,i.2⟩
  have he (a : s) : Option.map project (e a) = a.val := by
    unfold e
    split <;> simp_all [project]
  have hi : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    rw [← he a,← he b,h]
  have hx := (finite_representatives (fun f : t => f.val) Subtype.val_injective
    (fun f => U f.val) (fun f => hspan f.val)).comp e hi
  convert hx using 1
  funext a
  change representativeTuple id U a.val =
    representativeTuple (fun f : t => f.val) (fun f => U f.val) (e a)
  rw [← he a]
  cases e a <;> rfl

/-- Changing an arbitrary finite prefix of every canonical sequence preserves
joint linear independence. The exceptional prefix may depend on both indices. -/
theorem all_finite_prefixes (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f j, U f j =ᶠ[atTop] f.companion j) :
    LinearIndependent (RatFunc ℂ) (representativeTuple id U) := by
  apply all_representatives U
  intro f j
  rw [← Germ.coe_eq.mpr (hU f j)]
  exact Submodule.subset_span (Set.mem_range_self j)

/-- Unconditional linear independence, including `1`, for representatives
of arbitrary rational bases of every companion solution space. -/
theorem all_bases_with_one
    (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ f.solutions)
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    LinearIndependent (RatFunc ℂ) (representativeTuple id U) := by
  apply all_representatives U
  intro f j
  let x : f.solutions := ⟨_,f.companion_mem j⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨(B f).repr x,?_⟩
  have he := congrArg f.solutions.subtype ((B f).sum_repr x)
  rw [map_sum] at he
  simpa only [hU,map_smul,Submodule.subtype_apply] using he

/-- The arbitrary-basis form of joint linear independence. -/
theorem all_bases
    (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ f.solutions)
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    LinearIndependent (RatFunc ℂ) (fun i : Index => series (U i.1 i.2)) :=
  (all_bases_with_one B U hU).comp Option.some (Option.some_injective _)

/-- The same conclusion applies to the rational solution spaces of any
annihilators of the proven least orders. -/
theorem all_minimal_recurrences
    (Q : ∀ f : Label, Fin (f.width+1) → RatFunc ℂ)
    (hl : ∀ f, Q f (Fin.last _) ≠ 0)
    (hf : ∀ f, FactorCriterion.Ann (Q f) f.source)
    (B : ∀ f : Label, Module.Basis (Fin f.width) ℚ (AperySpace.rationalSolutions (Q f)))
    (U : ∀ f : Label, Fin f.width → ℕ → ℚ)
    (hU : ∀ f i, (U f i : SequenceGerm) = (B f i).val) :
    LinearIndependent (RatFunc ℂ) (fun i : Index => series (U i.1 i.2)) := by
  have transfer (A : Label → Submodule ℚ SequenceGerm) (hA : A = Label.solutions)
      (C : ∀ f : Label, Module.Basis (Fin f.width) ℚ (A f))
      (hC : ∀ f i, (U f i : SequenceGerm) = (C f i).val) :
      LinearIndependent (RatFunc ℂ) (fun i : Index => series (U i.1 i.2)) := by
    subst A
    exact all_bases C U hC
  exact transfer (fun f => AperySpace.rationalSolutions (Q f))
    (funext fun f => f.solution_space _ (hl f) (hf f)) B hU

end
end BinomialPowerSums.Coincident
