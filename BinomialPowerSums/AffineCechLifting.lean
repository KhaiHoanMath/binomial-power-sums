import BinomialPowerSums.AffineLocalPrimitives
import BinomialPowerSums.RelativeSheafCech
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Lifting global sections by a Čech correction

For a short exact sequence of sheaves of vector spaces on an affine spectrum,
the differences of local lifts form a Čech one-cocycle with values in the
kernel. Vanishing of its class lets the corrected lifts glue. We apply this
criterion to the relative differential forms on the torus–cube charts.
-/

namespace BinomialPowerSums.AffineCechLifting

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AffineRegular AffineCech RelativeTopDeRham RelativeFormFaces
open scoped Classical
noncomputable section
universe u
variable {K R ι : Type u} [Field K] [CommRing R]
variable (F : VectorSheaf K R) (f : ι → R)
set_option backward.isDefEq.respectTransparency false

abbrev Row (n : ℕ) := (s : Fin n → ι) → F.obj.obj (op (chart f s))

private abbrev res {V U : Opens (PrimeSpectrum.Top R)} (h : V ≤ U)
    (x : F.obj.obj (op U)) := (F.obj.map (homOfLE h).op) x

private theorem res_res {U V W : Opens (PrimeSpectrum.Top R)} (h : W ≤ V) (e : V ≤ U)
    (x : F.obj.obj (op U)) : res F h (res F e x) = res F (h.trans e) x :=
  (CategoryTheory.congr_fun (F.obj.map_comp (homOfLE e).op (homOfLE h).op) x).symm

private def readRow {p : ℕ} (a : Row F f p) (s : Fin p → ι) (W : Opens (PrimeSpectrum.Top R))
    (h : W ≤ chart f s) := res F h (a s)

/-- Alternating restrictions for any sheaf of vector spaces. Tuple length is
one greater than the usual Čech degree. -/
def differential {p : ℕ} (a : Row F f p) : Row F f (p+1) := fun s =>
  ∑ i, (-1 : ℤ)^i.val • res F (chart_le_delete f s i) (a (i.removeNth s))

private theorem read_diff {p : ℕ} (a : Row F f p) (s : Fin (p+1) → ι) (W)
    (h : W ≤ chart f s) : readRow F f (differential F f a) s W h =
    ∑ i : Fin (p+1), (-1 : ℤ)^i.val • readRow F f a (i.removeNth s) W
      (h.trans (chart_le_delete f s i)) := by
  unfold readRow differential
  simp only [res, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (res_res F h _ _)

private theorem del20 (s : Fin 2 → ι) : (0 : Fin 2).removeNth s = ![s 1] := by
  funext i; fin_cases i; rfl
private theorem del21 (s : Fin 2 → ι) : (1 : Fin 2).removeNth s = ![s 0] := by
  funext i; fin_cases i; rfl
private theorem same_read {p : ℕ} (a : Row F f p) {s t : Fin p → ι}
    (e : s = t) (W : Opens (PrimeSpectrum.Top R)) (hs : W ≤ chart f s) (ht : W ≤ chart f t) :
    readRow F f a s W hs = readRow F f a t W ht := by
  subst t
  rfl

/-- The ordered Čech differential squares to zero in every degree:
the two orders of omitting any pair of indices give opposite signs. -/
theorem differential_squared {p : ℕ} (a : Row F f p) :
    differential F f (differential F f a) = 0 := by
  funext s
  have e (v : Row F f (p+2)) : readRow F f v s (chart f s) le_rfl = v s := by
    simp [readRow,res]
  change differential F f (differential F f a) s = 0
  rw [← e (differential F f (differential F f a))]
  simp only [read_diff, Finset.smul_sum, Fin.sum_sum_eq_sum_triangle_add,
    Fin.val_castSucc, Fin.val_succ]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ici] at hj
  have es : j.removeNth (i.castSucc.removeNth s) = i.removeNth (j.succ.removeNth s) := by
    rw [Fin.removeNth_removeNth_eq_swap]
    simp [Fin.predAbove, not_lt_of_ge hj, Fin.succAbove]
  rw [same_read F f a es _ _ _]
  simp only [pow_succ, mul_neg, mul_one, neg_smul]
  rw [smul_comm]
  exact add_neg_cancel _

private theorem read_diff_one (a : Row F f 1) (s : Fin 2 → ι) (W)
    (h : W ≤ chart f s) :
    readRow F f (differential F f a) s W h =
      readRow F f a ![s 1] W (by simpa only [del20] using h.trans (chart_le_delete f s 0)) -
      readRow F f a ![s 0] W (by simpa only [del21] using h.trans (chart_le_delete f s 1)) := by
  rw [read_diff, Fin.sum_univ_two]
  simp only [del20, del21]
  simp [sub_eq_add_neg]

/-- The differences of local sections form a Čech one-cocycle. -/
theorem differential_squared_one (a : Row F f 1) :
    differential F f (differential F f a) = 0 :=
  differential_squared F f a

variable {F} {G : VectorSheaf K R}

def mapRow (φ : F ⟶ G) {p : ℕ} (a : Row F f p) : Row G f p := fun s =>
  φ.hom.app _ (a s)

theorem map_res (φ : F ⟶ G) {U V : Opens (PrimeSpectrum.Top R)} (h : V ≤ U)
    (x : F.obj.obj (op U)) : φ.hom.app _ (res F h x) = res G h (φ.hom.app _ x) :=
  CategoryTheory.congr_fun (φ.hom.naturality (homOfLE h).op) x

theorem mapRow_differential (φ : F ⟶ G) {p : ℕ} (a : Row F f p) :
    mapRow f φ (differential F f a) = differential G f (mapRow f φ a) := by
  funext s
  simp only [mapRow, differential, map_sum, map_zsmul, map_res]

abbrev sectionFunctor (U : Opens (PrimeSpectrum.Top R)) :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology (PrimeSpectrum.Top R))
    (ModuleCat.{u} K)).obj (op U)

private instance sectionFunctor_additive (U : Opens (PrimeSpectrum.Top R)) :
    (sectionFunctor (K := K) U).Additive where
  map_add := rfl

private instance sectionFunctor_limits (U : Opens (PrimeSpectrum.Top R)) :
    Limits.PreservesLimits (sectionFunctor (K := K) U) :=
  inferInstanceAs (Limits.PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
    (evaluation _ _).obj (op U)))

theorem mapRow_injective (φ : F ⟶ G) [Mono φ] (p : ℕ) :
    Function.Injective (mapRow f φ (p := p)) := by
  intro a b e
  funext s
  apply (ModuleCat.mono_iff_injective ((sectionFunctor (K := K) (chart f s)).map φ)).mp inferInstance
  exact congrFun e s

theorem row_exact_of_left_exact (S : ShortComplex (VectorSheaf K R))
    (hS : S.ShortExact) {p : ℕ} (a : Row S.X₂ f p) (h : mapRow f S.g a = 0) :
    ∃ b : Row S.X₁ f p, mapRow f S.f b = a := by
  have H (s : Fin p → ι) := ((Functor.preservesFiniteLimits_tfae
      (sectionFunctor (K := K) (chart f s))).out 1 3 rfl rfl).mpr inferInstance S
        ⟨hS.exact, hS.mono_f⟩
  choose b hb using fun s => (ShortComplex.moduleCat_exact_iff _).mp (H s).1 (a s) (congrFun h s)
  exact ⟨b,funext hb⟩

private theorem one_chart_le {U : Opens (PrimeSpectrum.Top R)}
    (le : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ U) (s : Fin 1 → ι) : chart f s ≤ U := by
  simpa [chart, denominator] using le (s 0)

private abbrev augment {U : Opens (PrimeSpectrum.Top R)}
    (le : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ U) (x : G.obj.obj (op U)) : Row G f 1 :=
  fun s => res G (one_chart_le f le s) x

private theorem diff_augment {U : Opens (PrimeSpectrum.Top R)}
    (le : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ U) (x : G.obj.obj (op U)) :
    differential G f (augment f le x) = 0 := by
  funext s
  have e := read_diff_one G f (augment f le x) s (chart f s) le_rfl
  simp only [readRow, augment, res_res] at e
  simpa [res] using e

private theorem singleton_chart (i : ι) : chart f ![i] = PrimeSpectrum.basicOpen (f i) := by
  simp [chart, denominator]

private theorem pair_chart (i j : ι) :
    chart f ![i,j] = chart f ![i] ⊓ chart f ![j] := by
  simp [chart, denominator, Fin.prod_univ_two, PrimeSpectrum.basicOpen_mul]

private theorem cocycle_glues (G : VectorSheaf K R) (W : Opens (PrimeSpectrum.Top R))
    (le : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ W)
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = W)
    (a : Row G f 1) (ha : differential G f a = 0) :
    ∃ x : G.obj.obj (op W), ∀ i : ι, res G (one_chart_le f le ![i]) x = a ![i] := by
  let U (i : ι) := chart f ![i]
  have hc : W ≤ iSup U := by simpa only [U, singleton_chart] using cover.ge
  have hcompat : TopCat.Presheaf.IsCompatible G.obj U (fun i => a ![i]) := by
    intro i j
    have e := read_diff_one G f a ![i,j] (U i ⊓ U j) (by rw [pair_chart])
    rw [ha] at e
    have z : readRow G f 0 ![i,j] (U i ⊓ U j) (by rw [pair_chart]) = 0 := by simp [readRow, res]
    exact (sub_eq_zero.mp (e.symm.trans z)).symm
  obtain ⟨x,hx,_⟩ := TopCat.Sheaf.existsUnique_gluing' G U W (fun i => homOfLE (one_chart_le f le ![i])) hc
    (fun i => a ![i]) hcompat
  exact ⟨x,hx⟩


/-- Čech one-cocycles are coboundaries on finite distinguished covers of U. -/
def OneCocyclesAt (F : VectorSheaf K R) (U : Opens (PrimeSpectrum.Top R)) : Prop :=
  ∀ (ι : Type u) [Fintype ι] (f : ι → R), (⨆ i, PrimeSpectrum.basicOpen (f i)) = U →
    ∀ (a : Row F f 2), differential F f a = 0 → ∃ b : Row F f 1, differential F f b = a

/-- Every Čech one-cocycle is a coboundary on finite standard covers of the spectrum. -/
def OneCocyclesAreBoundaries (F : VectorSheaf K R) : Prop := OneCocyclesAt F ⊤

theorem mapRow_zero (φ : F ⟶ G) (p : ℕ) : mapRow f φ (0 : Row F f p) = 0 := by
  funext s
  exact map_zero _

theorem mapRow_comp_zero (S : ShortComplex (VectorSheaf K R)) {p : ℕ}
    (a : Row S.X₁ f p) : mapRow f S.g (mapRow f S.f a) = 0 := by
  funext s
  exact (S.map (sectionFunctor (K := K) (chart f s))).moduleCat_zero_apply (a s)

theorem mapRow_sub (φ : F ⟶ G) {p : ℕ} (a b : Row F f p) :
    mapRow f φ (a-b) = mapRow f φ a - mapRow f φ b := by
  funext s
  exact map_sub _ _ _

theorem mapRow_add (φ : F ⟶ G) {p : ℕ} (a b : Row F f p) :
    mapRow f φ (a+b) = mapRow f φ a + mapRow f φ b := by
  funext s
  exact map_add _ _ _

theorem diff_add {p : ℕ} (a b : Row F f p) :
    differential F f (a+b) = differential F f a + differential F f b := by
  funext s
  simp [differential, res, smul_add, Finset.sum_add_distrib]

theorem diff_sub {p : ℕ} (a b : Row F f p) :
    differential F f (a - b) = differential F f a - differential F f b := by
  funext s
  simp [differential, res, smul_sub, Finset.sum_sub_distrib]

/-- For an exact extension, vanishing of the kernel's Čech one-cocycles
makes the last map surjective on sections of a quasi-compact open. -/
theorem epi_sections_at_of_oneCocycles (S : ShortComplex (VectorSheaf K R)) (hS : S.ShortExact)
    (W : Opens (PrimeSpectrum.Top R)) (hW : IsCompact W.1)
    (hker : OneCocyclesAt S.X₁ W) : Epi ((sectionFunctor (K := K) W).map S.g) := by
  classical
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  let := hS.epi_g
  let := hS.mono_f
  obtain ⟨T,f,le,hcov,hl⟩ := finite_standard_lifts S.g W hW x
  have localLift (s : Fin 1 → T) : ∃ y : S.X₂.obj.obj (op (chart f s)),
      S.g.hom.app _ y = augment f le x s := by
    have es : s = ![s 0] := by funext i; fin_cases i; rfl
    rw [es]
    let Lifts (V : Opens (PrimeSpectrum.Top R)) (h : V ≤ W) : Prop :=
      ∃ y : S.X₂.obj.obj (op V), S.g.hom.app _ y = res S.X₃ h x
    change Lifts (chart f ![s 0]) _
    simpa only [singleton_chart] using (show Lifts (PrimeSpectrum.basicOpen (f (s 0))) _ from hl (s 0))
  choose a ha using localLift
  have ha' : mapRow f S.g a = augment f le x := funext ha
  have hd : mapRow f S.g (differential S.X₂ f a) = 0 := by
    rw [mapRow_differential, ha', diff_augment]
  obtain ⟨z,hz⟩ := row_exact_of_left_exact f S hS _ hd
  have hc : differential S.X₁ f z = 0 := by
    apply mapRow_injective f S.f 3
    rw [mapRow_differential, hz, differential_squared_one, mapRow_zero]
  obtain ⟨b,hb⟩ := hker T f hcov z hc
  let a' : Row S.X₂ f 1 := a - mapRow f S.f b
  have hfix : differential S.X₂ f a' = 0 := by
    rw [show a' = _ from rfl, diff_sub, ← mapRow_differential, hb, hz, sub_self]
  obtain ⟨y,hy⟩ := cocycle_glues f S.X₂ W le hcov a' hfix
  refine ⟨y,?_⟩
  let U (i : T) := chart f ![i]
  apply TopCat.Sheaf.eq_of_locally_eq' S.X₃ U W (fun i => homOfLE (one_chart_le f le ![i]))
    (by simpa only [U, singleton_chart] using hcov.ge)
  intro i
  change res S.X₃ (one_chart_le f le ![i]) (S.g.hom.app _ y) = _
  rw [← map_res, hy i]
  have zero : S.g.hom.app (op (U i)) (S.f.hom.app _ (b ![i])) = 0 :=
    ((S.map (sectionFunctor (K := K) (U i))).moduleCat_zero_apply (b ![i]))
  change S.g.hom.app _ (a ![i] - S.f.hom.app _ (b ![i])) = _
  rw [map_sub, zero, sub_zero, ha]

/-- The global version on the affine spectrum. -/
theorem epi_sections_of_oneCocycles (S : ShortComplex (VectorSheaf K R)) (hS : S.ShortExact)
    (hker : OneCocyclesAreBoundaries S.X₁) : Epi ((globalSectionsFunctor K R).map S.g) :=
  epi_sections_at_of_oneCocycles S hS ⊤ (isCompact_univ (X := PrimeSpectrum R)) hker

/-- The relative sheaf in exterior degree q on the specified torus–cube chart. -/
abbrev chartFormTerm {t c : ℕ} (B : MvPolynomial (Index t c) K) (q : ℕ) :=
  formSheaf K (fun j : Fin c => (finSumFinEquiv : Index t c ≃ _) (.inr j))
    (fun j => coordinate B (.inr j)) q

/-- The actual sheaf kernel condition for the obstruction-lifting theorem. -/
theorem chart_oneCocycles {t c : ℕ} (B : MvPolynomial (Index t c) K) (q : ℕ) :
    OneCocyclesAreBoundaries (chartFormTerm B q) := by
  intro ι _ f cover a ha
  exact RelativeSheafCech.row_exact B f cover 1 q a ha

/-- Every short exact sequence beginning with the degree-q relative form
sheaf stays exact on global sections. -/
theorem chart_epi_sections {t c : ℕ} (B : MvPolynomial (Index t c) K) (q : ℕ)
    (S : ShortComplex (VectorSheaf K (OpenRing B))) (hS : S.ShortExact)
    (e : S.X₁ = chartFormTerm B q) : Epi ((globalSectionsFunctor K (OpenRing B)).map S.g) := by
  apply epi_sections_of_oneCocycles S hS
  rw [e]
  exact chart_oneCocycles B q

end
end BinomialPowerSums.AffineCechLifting
