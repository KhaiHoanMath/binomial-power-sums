import BinomialPowerSums.DixonAffineSmooth
import BinomialPowerSums.ReducedProjectiveCharts
/-! # A smooth proper model of the Dixon elliptic curve
Over a field with t nonzero, the change of coordinates [x:y:z] ↦ [x:y:tz]
takes the projective Weierstrass equation y²z+xyz+tyz²=x³ to
YZ(X+Y+Z)=tX³. Exchanging Y and Z preserves this cubic. The coordinate
opens D₊(Y) and D₊(Z) therefore have the same affine equation.
We identify both opens of the reduced projective zero locus with the full
Weierstrass coordinate ring and verify smoothness on their union.
-/
namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open AlgebraicGeometry CategoryTheory MvPolynomial ProjectivePolynomialChart
open FullAffine ReducedCharts
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] (t : k)
abbrev Idx := Option Bool
abbrev Space := projectiveSpace Idx k
def cubic : MvPolynomial Idx k :=
  X (some false)*X (some true)*(X none+X (some false)+X (some true))-C t * X none^3
theorem homogeneous : (cubic t).IsHomogeneous 3 :=
  (((isHomogeneous_X k (some false)).mul (isHomogeneous_X k (some true))).mul
    (((isHomogeneous_X k none).add (isHomogeneous_X k (some false))).add (isHomogeneous_X k (some true)))).sub
      ((isHomogeneous_X_pow (R:=k) none 3).C_mul t)

def closedLocus : TopologicalSpace.Closeds (projectiveSpace Idx k) :=
  ⟨(Proj.basicOpen (Grading Idx k) (cubic t))ᶜ, (Proj.basicOpen _ _).isOpen.isClosed_compl⟩
abbrev model := ReducedCharts.locus (closedLocus t)
def toBase := ReducedCharts.inclusion (closedLocus t) ≫ structureMap Idx k
instance : IsProper (toBase t) := by unfold toBase; infer_instance

abbrev V (s : Bool) := { j : Idx // j ≠ some s }
abbrev P (s : Bool) := MvPolynomial (V s) k
def u (s : Bool) : P (k:=k) s := X ⟨none,by simp⟩
def v (s : Bool) : P (k:=k) s := X ⟨some (!s),by simp⟩
def chartEquation (s : Bool) : P (k:=k) s :=
  v s * (u s+v s+1) - C t*(u s)^3

/-- The projective zero locus on the pivot chart is the stated affine equation. -/
theorem chart_preimage (s : Bool) :
    (chartInclusion Idx k (some s)) ⁻¹ᵁ Proj.basicOpen (Grading Idx k) (cubic t) =
      PrimeSpectrum.basicOpen (chartEquation t s) := by
  rw [chartInclusion, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (𝒜 := Grading Idx k) (isHomogeneous_X k (some s)) one_pos (homogeneous t) (by decide : 0<3)]
  change PrimeSpectrum.basicOpen ((chartEquiv k (some s)) _) = _
  congr 1
  rw [chartEquiv_mk]
  cases s <;> simp [chartEquation,cubic,u,v]
  ring

def toRing (s : Bool) : P (k:=k) s →ₐ[k] Ring t :=
  MvPolynomial.aeval (fun j => algebraMap k (Ring t) t⁻¹ *
    (if j.val = none then x t else y t))
@[simp] theorem toRing_u (s : Bool) : toRing t s (u s) = algebraMap k (Ring t) t⁻¹ * x t := by
  simp [toRing,u]
@[simp] theorem toRing_v (s : Bool) : toRing t s (v s) = algebraMap k (Ring t) t⁻¹ * y t := by
  simp [toRing,v]

/-- The chart map is a closed immersion in the affine plane. -/
theorem surj_toRing (s : Bool) (ht : t ≠ 0) : Function.Surjective (toRing t s) := by
  let A := toRing t s
  have hc : toRing t s (C t) = algebraMap k (Ring t) t := (toRing t s).commutes t
  have hs : algebraMap k (Ring t) t * algebraMap k (Ring t) t⁻¹=1 := by rw [← map_mul, mul_inv_cancel₀ ht,map_one]
  have hx : x t ∈ A.range := ⟨C t * u s, by
    change toRing t s _ = _
    rw [map_mul, hc, toRing_u, ← mul_assoc, hs, one_mul]⟩
  have hy : y t ∈ A.range := ⟨C t * v s, by
    change toRing t s _ = _
    rw [map_mul, hc, toRing_v, ← mul_assoc,hs,one_mul]⟩
  intro a
  change a ∈ A.range
  refine AdjoinRoot.induction_on (F t) a ?_
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using A.range.add_mem hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    apply A.range.mul_mem _ (A.range.pow_mem hy _)
    change AdjoinRoot.of _ c ∈ A.range
    induction c using Polynomial.induction_on' with
    | add p q hp hq => simpa using A.range.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact A.range.mul_mem (A.range.algebraMap_mem c) (A.range.pow_mem hx _)

private theorem normalized_equation {R : Type*} [CommRing R] {T z a b : R} (h : T*z=1) :
    z*b*(z*a+z*b+1)-T*(z*a)^3 = z^2*equation T a b := by
  dsimp [equation]
  linear_combination (-z*b-z^2*a^3)*(h)

theorem toRing_equation (s : Bool) (ht : t≠0) : toRing t s (chartEquation t s)=0 := by
  have h : algebraMap k (Ring t) t * algebraMap k (Ring t) t⁻¹=1 := by rw [← map_mul, mul_inv_cancel₀ ht,map_one]
  have hc : toRing t s (C t) = algebraMap k (Ring t) t := (toRing t s).commutes t
  have H := normalized_equation (a:=x t) (b:=y t) h
  simp only [chartEquation,map_sub,map_mul,map_add,map_one,map_pow,toRing_u,toRing_v,hc,
    H,satisfies,mul_zero]

/-- Every affine point of the zero locus is a point of the Weierstrass coordinate ring. -/
theorem chartRange (s : Bool) (ht : t≠0) :
    Set.range (PrimeSpectrum.comap (toRing t s).toRingHom) =
      (PrimeSpectrum.basicOpen (chartEquation t s) : Set (PrimeSpectrum (P (k:=k) s)))ᶜ := by
  ext p
  simp only [Set.mem_compl_iff,SetLike.mem_coe,PrimeSpectrum.mem_basicOpen,not_not]
  change (∃ q : PrimeSpectrum (Ring t), PrimeSpectrum.comap (toRing t s).toRingHom q = p) ↔ chartEquation t s ∈ p.asIdeal
  constructor
  · rintro ⟨q,rfl⟩
    change toRing t s (chartEquation t s) ∈ q.asIdeal
    rw [toRing_equation t s ht]
    exact q.asIdeal.zero_mem
  · intro hp
    let Q := P (k:=k) s ⧸ p.asIdeal
    let π := Ideal.Quotient.mkₐ k p.asIdeal
    let τ := algebraMap k Q t
    let a := τ*π (u s)
    let b := τ*π (v s)
    have hinv : algebraMap k Q t⁻¹ * τ=1 := by
      change algebraMap k Q t⁻¹ * algebraMap k Q t=1
      rw [← map_mul, inv_mul_cancel₀ ht,map_one]
    have h : π (chartEquation t s)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    have hc : π (C t) = τ := π.commutes t
    have hr : π (v s)*(π (u s)+π (v s)+1)-τ*(π (u s))^3=0 := by
      simpa only [chartEquation,map_sub,map_mul,map_add,map_one,map_pow,hc] using h
    have hab : equation τ a b=0 := by
      dsimp only [a,b,equation]
      linear_combination τ^2*hr
    let m := pointMap t a b hab
    have hh : m.comp (toRing t s)= π := by
      apply MvPolynomial.algHom_ext
      intro i
      obtain ⟨i,hi⟩ := i
      cases i with
      | none =>
        change m (toRing t s (u s))=_
        rw [toRing_u,map_mul,m.commutes,pointMap_x]
        change _ *(τ * π (u s))=π (u s)
        rw [← mul_assoc,hinv,one_mul]
      | some j =>
        have hj : j = !s := by cases s <;> cases j <;> simp_all
        subst j
        change m (toRing t s (v s))=_
        rw [toRing_v,map_mul,m.commutes,pointMap_y]
        change _ *(τ * π (v s))=π (v s)
        rw [← mul_assoc,hinv,one_mul]
    refine ⟨PrimeSpectrum.comap m.toRingHom ⟨⊥,inferInstance⟩,?_⟩
    apply PrimeSpectrum.ext
    ext z
    change m (toRing t s z)=0 ↔ _
    have hh' : m (toRing t s z)=π z := DFunLike.congr_fun hh z
    rw [hh']
    exact Ideal.Quotient.eq_zero_iff_mem
/-- The affine Weierstrass curve in the projective chart indexed by s. -/
def planeMap (s : Bool) : Spec (.of (Ring t)) ⟶ projectiveSpace Idx k :=
  Spec.map (CommRingCat.ofHom (toRing t s).toRingHom) ≫ chartInclusion Idx k (some s)

theorem closed_chart (s : Bool) (ht : t ≠ 0) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (toRing t s).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (surj_toRing t s ht)

private theorem planeRange (s : Bool) (ht : t ≠ 0) :
    Set.range (planeMap t s) = (closedLocus t : Set _) ∩
      (chartInclusion Idx k (some s)).opensRange := by
  let j := chartInclusion Idx k (some s)
  have h := chart_preimage t s
  change Set.range (j ∘ PrimeSpectrum.comap (toRing t s).toRingHom) = _
  rw [Set.range_comp, chartRange t s ht]
  have he : ((PrimeSpectrum.basicOpen (chartEquation t s) : Set (PrimeSpectrum (P (k:=k) s)))ᶜ) = j ⁻¹' (closedLocus t : Set _) := by
    change _ = (j ⁻¹' ((Proj.basicOpen (Grading Idx k) (cubic t)).carrier))ᶜ
    exact (congrArg (fun U : TopologicalSpace.Opens _ => U.carrierᶜ) h).symm
  rw [he,Set.image_preimage_eq_inter_range]
  rfl

/-- Each copy of the affine cubic maps into the proper reduced projective model. -/
def chartMap (s : Bool) (ht : t ≠ 0) : Spec (.of (Ring t)) ⟶ model t :=
  ReducedCharts.lift (closedLocus t) (planeMap t s) ((planeRange t s ht) ▸ Set.inter_subset_left)

theorem chart_open (s : Bool) (ht : t≠0) : IsOpenImmersion (chartMap t s ht) := by
  have := closed_chart t s ht
  have : IsImmersion (planeMap t s) := by unfold planeMap; infer_instance
  exact open_of_range _ _ _ (planeRange t s ht)

theorem chart_over (s : Bool) (ht : t≠0) :
    chartMap t s ht ≫ toBase t = Spec.map (CommRingCat.ofHom (algebraMap k (Ring t))) := by
  rw [toBase,← Category.assoc,chartMap,ReducedCharts.lift_fac,planeMap,Category.assoc,structureOnChart,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (toRing t s).commutes

private theorem has_pivot (p : projectiveSpace Idx k) (hp : p ∈ closedLocus t) (ht : t≠0) :
    ∃ s : Bool, p ∈ (chartInclusion Idx k (some s)).opensRange := by
  have hp' : cubic t ∈ p.asHomogeneousIdeal.toIdeal := Classical.not_not.mp hp
  have hside (s : Bool) : (chartInclusion Idx k (some s)).opensRange =
      Proj.basicOpen _ (X (some s)) := by
    exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)
  by_contra h
  push Not at h
  have hz (s : Bool) : X (some s) ∈ p.asHomogeneousIdeal.toIdeal := by
    specialize h s
    rw [hside] at h
    exact Classical.not_not.mp h
  let I := p.asHomogeneousIdeal.toIdeal
  have hterm : X (some false)*X (some true)*(X none+X (some false)+X (some true)) ∈ I :=
    I.mul_mem_right _ (I.mul_mem_right _ (hz false))
  have hm : C t * X none^3 ∈ I := by
    convert I.sub_mem hterm hp' using 1
    unfold cubic
    ring
  have ht' : C t ∉ I := fun h => p.isPrime.ne_top (I.eq_top_of_isUnit_mem h
    ((isUnit_iff_ne_zero.mpr ht).map C))
  have hX : X none ∈ I := p.isPrime.mem_of_pow_mem _ ((p.isPrime.mem_or_mem hm).resolve_left ht')
  have hun : p ∈ ⨆ i : Idx, Proj.basicOpen (Grading Idx k) (X i) := by
    rw [iSup_coordinateOpens]
    trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hun
  cases j with
  | none => exact hj hX
  | some s => exact hj (hz s)

private theorem covers (ht : t≠0) (p : model t) :
    ∃ s, p ∈ Set.range (chartMap t s ht) := by
  let i := ReducedCharts.inclusion (closedLocus t)
  have hz : i p ∈ closedLocus t := by
    change i p ∈ (closedLocus t : Set _)
    rw [← ReducedCharts.range_inclusion]
    exact Set.mem_range_self p
  obtain ⟨s,hp⟩ := has_pivot t _ hz ht
  obtain ⟨a,ha⟩ : i p ∈ Set.range (planeMap t s) := by rw [planeRange]; exact ⟨hz,hp⟩; exact ht
  exact ⟨s,a,i.isClosedEmbedding.injective ((congr($(ReducedCharts.lift_fac _ _ _) a)).trans ha)⟩

/-- The two full affine Weierstrass charts cover the scheme, including infinity. -/
def cover (ht : t≠0) : (model t).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun _ => Spec (.of (Ring t))) (fun s => chartMap t s ht)
    (covers t ht) (fun s => chart_open t s ht)

attribute [local instance] chart_open

/-- Each chart image is the inverse image of the corresponding projective
coordinate open. -/
theorem chart_opensRange (s : Bool) (ht : t≠0) :
    (chartMap t s ht).opensRange = (ReducedCharts.inclusion (closedLocus t)) ⁻¹ᵁ
      (Proj.basicOpen (Grading Idx k) (X (some s))) := by
  let i := ReducedCharts.inclusion (closedLocus t)
  have hside : (chartInclusion Idx k (some s)).opensRange =
      Proj.basicOpen _ (X (some s)) :=
    (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)
  rw [← hside]
  ext p
  have hz : i p ∈ (closedLocus t : Set _) := by
    rw [← ReducedCharts.range_inclusion]
    exact Set.mem_range_self p
  have h : chartMap t s ht ≫ i = planeMap t s := ReducedCharts.lift_fac .. 
  change (∃ z,chartMap t s ht z=p) ↔ i p ∈ (chartInclusion Idx k (some s)).opensRange
  constructor
  · rintro ⟨z,rfl⟩
    rw [show i (chartMap t s ht z)=planeMap t s z from congr($h z)]
    exact ((planeRange t s ht ▸ Set.mem_range_self z) :
      planeMap t s z ∈ (closedLocus t : Set _) ∩ (chartInclusion Idx k (some s)).opensRange).2
  · intro hp
    obtain ⟨z,hz'⟩ : i p ∈ Set.range (planeMap t s) := by rw [planeRange t s ht]; exact ⟨hz,hp⟩
    exact ⟨z,i.isClosedEmbedding.injective ((congr($h z)).trans hz')⟩

/-- The common open of the two charts is D(y) in the first Weierstrass ring. -/
theorem chart_intersection (s : Bool) (ht : t≠0) :
    (chartMap t s ht) ⁻¹ᵁ (chartMap t (!s) ht).opensRange = PrimeSpectrum.basicOpen (y t) := by
  have hh : (chartInclusion Idx k (some s)) ⁻¹ᵁ
      Proj.basicOpen (Grading Idx k) (X (some (!s))) = PrimeSpectrum.basicOpen (v (k:=k) s) := by
    rw [chartInclusion,Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen (𝒜 := Grading Idx k) (isHomogeneous_X k (some s)) one_pos
        (isHomogeneous_X k (some (!s))) one_pos]
    change PrimeSpectrum.basicOpen ((chartEquiv k (some s)) _) = _
    congr 1
    rw [chartEquiv_mk]
    cases s <;> simp [v]
  rw [chart_opensRange,← Scheme.Hom.comp_preimage,chartMap,ReducedCharts.lift_fac,planeMap,
    Scheme.Hom.comp_preimage,hh]
  change PrimeSpectrum.basicOpen (toRing t s (v s))=_
  rw [toRing_v,PrimeSpectrum.basicOpen_mul]
  have hunit : IsUnit (algebraMap k (Ring t) t⁻¹) := ((isUnit_iff_ne_zero.mpr (inv_ne_zero ht)).map _)
  ext p
  change (algebraMap k (Ring t) t⁻¹ ∉ p.asIdeal ∧ y t ∉ p.asIdeal) ↔ y t ∉ p.asIdeal
  exact and_iff_right (fun h => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem h hunit))

/-- The proper projective cubic is smooth over the parameter field everywhere. -/
theorem smooth_proper (hΔ : t^3*(1-27*t)≠0) : Smooth (toBase t) ∧ IsProper (toBase t) := by
  have ht : t≠0 := by rintro rfl; simp at hΔ
  refine ⟨?_,inferInstance⟩
  apply IsZariskiLocalAtSource.of_openCover (P:=@Smooth) (cover t ht)
  intro s
  change Smooth (chartMap t s ht ≫ toBase t)
  rw [chart_over,HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (FullAffine.smooth t hΔ)

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
