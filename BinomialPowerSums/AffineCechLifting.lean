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
private theorem del30 (s : Fin 3 → ι) : (0 : Fin 3).removeNth s = ![s 1, s 2] := by
  funext i; fin_cases i <;> rfl
private theorem del31 (s : Fin 3 → ι) : (1 : Fin 3).removeNth s = ![s 0, s 2] := by
  funext i; fin_cases i <;> rfl
private theorem del32 (s : Fin 3 → ι) : (2 : Fin 3).removeNth s = ![s 0, s 1] := by
  funext i; fin_cases i <;> rfl

private theorem read_diff_one (a : Row F f 1) (s : Fin 2 → ι) (W)
    (h : W ≤ chart f s) :
    readRow F f (differential F f a) s W h =
      readRow F f a ![s 1] W (by simpa only [del20] using h.trans (chart_le_delete f s 0)) -
      readRow F f a ![s 0] W (by simpa only [del21] using h.trans (chart_le_delete f s 1)) := by
  rw [read_diff, Fin.sum_univ_two]
  simp only [del20, del21]
  simp [sub_eq_add_neg]

/-- The differences of any local sections are a Čech one-cocycle, also for
sheaves whose own higher Čech cohomology may be nonzero. -/
theorem differential_squared_one (a : Row F f 1) :
    differential F f (differential F f a) = 0 := by
  funext s
  change differential F f (differential F f a) s = 0
  have key := read_diff F f (differential F f a) s (chart f s) le_rfl
  rw [Fin.sum_univ_three] at key
  simp only [del30, del31, del32, read_diff_one] at key
  simp [readRow, res] at key
  exact key


variable {F} {G : VectorSheaf K R}

def mapRow (φ : F ⟶ G) {p : ℕ} (a : Row F f p) : Row G f p := fun s =>
  φ.hom.app _ (a s)

private theorem map_res (φ : F ⟶ G) {U V : Opens (PrimeSpectrum.Top R)} (h : V ≤ U)
    (x : F.obj.obj (op U)) : φ.hom.app _ (res F h x) = res G h (φ.hom.app _ x) :=
  CategoryTheory.congr_fun (φ.hom.naturality (homOfLE h).op) x

theorem mapRow_differential (φ : F ⟶ G) {p : ℕ} (a : Row F f p) :
    mapRow f φ (differential F f a) = differential G f (mapRow f φ a) := by
  funext s
  simp only [mapRow, differential, map_sum, map_zsmul, map_res]

private abbrev sectionFunctor (U : Opens (PrimeSpectrum.Top R)) :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology (PrimeSpectrum.Top R))
    (ModuleCat.{u} K)).obj (op U)

private instance sectionFunctor_additive (U : Opens (PrimeSpectrum.Top R)) :
    (sectionFunctor (K := K) U).Additive where
  map_add := rfl

private instance sectionFunctor_limits (U : Opens (PrimeSpectrum.Top R)) :
    Limits.PreservesLimits (sectionFunctor (K := K) U) :=
  inferInstanceAs (Limits.PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
    (evaluation _ _).obj (op U)))

private theorem mapRow_injective (φ : F ⟶ G) [Mono φ] (p : ℕ) :
    Function.Injective (mapRow f φ (p := p)) := by
  intro a b e
  funext s
  apply (ModuleCat.mono_iff_injective ((sectionFunctor (K := K) (chart f s)).map φ)).mp inferInstance
  exact congrFun e s

private theorem row_exact_of_left_exact (S : ShortComplex (VectorSheaf K R))
    (hS : S.ShortExact) {p : ℕ} (a : Row S.X₂ f p) (h : mapRow f S.g a = 0) :
    ∃ b : Row S.X₁ f p, mapRow f S.f b = a := by
  have H (s : Fin p → ι) := ((Functor.preservesFiniteLimits_tfae
      (sectionFunctor (K := K) (chart f s))).out 1 3 rfl rfl).mpr inferInstance S
        ⟨hS.exact, hS.mono_f⟩
  choose b hb using fun s => (ShortComplex.moduleCat_exact_iff _).mp (H s).1 (a s) (congrFun h s)
  exact ⟨b,funext hb⟩

private abbrev augment (x : G.obj.obj (op ⊤)) : Row G f 1 := fun _ => res G le_top x

private theorem diff_augment (x : G.obj.obj (op ⊤)) :
    differential G f (augment f x) = 0 := by
  funext s
  have e := read_diff_one G f (augment f x) s (chart f s) le_rfl
  simp only [readRow, augment, res_res] at e
  simpa [res] using e

private theorem singleton_chart (i : ι) : chart f ![i] = PrimeSpectrum.basicOpen (f i) := by
  simp [chart, denominator]

private theorem pair_chart (i j : ι) :
    chart f ![i,j] = chart f ![i] ⊓ chart f ![j] := by
  simp [chart, denominator, Fin.prod_univ_two, PrimeSpectrum.basicOpen_mul]

private theorem cocycle_glues (G : VectorSheaf K R)
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    (a : Row G f 1) (ha : differential G f a = 0) :
    ∃ x : G.obj.obj (op ⊤), ∀ i : ι, res G (show chart f ![i] ≤ ⊤ from le_top) x = a ![i] := by
  let U (i : ι) := chart f ![i]
  have hc : ⊤ ≤ iSup U := by simpa only [U, singleton_chart] using cover.ge
  have hcompat : TopCat.Presheaf.IsCompatible G.obj U (fun i => a ![i]) := by
    intro i j
    have e := read_diff_one G f a ![i,j] (U i ⊓ U j) (by rw [pair_chart])
    rw [ha] at e
    have z : readRow G f 0 ![i,j] (U i ⊓ U j) (by rw [pair_chart]) = 0 := by simp [readRow, res]
    exact (sub_eq_zero.mp (e.symm.trans z)).symm
  obtain ⟨x,hx,_⟩ := TopCat.Sheaf.existsUnique_gluing' G U ⊤ (fun _ => homOfLE le_top) hc
    (fun i => a ![i]) hcompat
  exact ⟨x,hx⟩


/-- Every Čech one-cocycle is a coboundary on each finite standard cover. -/
def OneCocyclesAreBoundaries (F : VectorSheaf K R) : Prop :=
  ∀ (ι : Type u) [Fintype ι] (f : ι → R), (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤ →
    ∀ (a : Row F f 2), differential F f a = 0 → ∃ b : Row F f 1, differential F f b = a

private theorem mapRow_zero (φ : F ⟶ G) (p : ℕ) : mapRow f φ (0 : Row F f p) = 0 := by
  funext s
  exact map_zero _

private theorem diff_sub (a b : Row F f 1) :
    differential F f (a - b) = differential F f a - differential F f b := by
  funext s
  simp [differential, res, smul_sub, Finset.sum_sub_distrib]

/-- For an exact extension, vanishing of the kernel's Čech one-cocycles
makes the last map surjective on affine global sections. -/
theorem epi_sections_of_oneCocycles (S : ShortComplex (VectorSheaf K R)) (hS : S.ShortExact)
    (hker : OneCocyclesAreBoundaries S.X₁) : Epi ((globalSectionsFunctor K R).map S.g) := by
  classical
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  let := hS.epi_g
  let := hS.mono_f
  obtain ⟨T,f,_,hcov,hl⟩ := finite_standard_lifts S.g ⊤ (isCompact_univ (X := PrimeSpectrum R)) x
  have localLift (s : Fin 1 → T) : ∃ y : S.X₂.obj.obj (op (chart f s)),
      S.g.hom.app _ y = augment f x s := by
    have es : s = ![s 0] := by funext i; fin_cases i; rfl
    rw [es]
    let Lifts (V : Opens (PrimeSpectrum.Top R)) : Prop := ∃ y : S.X₂.obj.obj (op V),
      S.g.hom.app _ y = res S.X₃ (show V ≤ ⊤ from le_top) x
    change Lifts (chart f ![s 0])
    rw [singleton_chart]
    exact hl (s 0)
  choose a ha using localLift
  have ha' : mapRow f S.g a = augment f x := funext ha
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
  obtain ⟨y,hy⟩ := cocycle_glues f S.X₂ hcov a' hfix
  refine ⟨y,?_⟩
  let U (i : T) := chart f ![i]
  apply TopCat.Sheaf.eq_of_locally_eq' S.X₃ U ⊤ (fun _ => homOfLE le_top)
    (by simpa only [U, singleton_chart] using hcov.ge)
  intro i
  change res S.X₃ (show U i ≤ ⊤ from le_top) (S.g.hom.app _ y) = _
  rw [← map_res, hy i]
  have zero : S.g.hom.app (op (U i)) (S.f.hom.app _ (b ![i])) = 0 :=
    ((S.map (sectionFunctor (K := K) (U i))).moduleCat_zero_apply (b ![i]))
  change S.g.hom.app _ (a ![i] - S.f.hom.app _ (b ![i])) = _
  rw [map_sub, zero, sub_zero, ha]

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
