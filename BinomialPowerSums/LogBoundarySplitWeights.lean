import BinomialPowerSums.LogBoundaryDivisorResidue
import BinomialPowerSums.SplitExteriorPullback

/-! # Intrinsic weights on the complement of one coordinate divisor

In the frame consisting of dT/T and a tangential cotangent basis, the
logarithmic forms have polynomial coefficients. Regular forms satisfy a
further divisibility by T in every wedge containing the normal direction. -/

namespace BinomialPowerSums.LogBoundary.SplitDivisor
noncomputable section
open KaehlerDifferential ProductLogResidue ProductLogResidue.SplitLaurent LaurentPolynomial RelativeTopDeRham
open scoped TensorProduct Polynomial ExteriorAlgebra LaurentPolynomial Classical
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d n : ℕ}
local notation "P" => Polynomial A
local notation "L" => A[T;T⁻¹]
local instance : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.toLaurent_C x).symm)
local instance : IsScalarTower K P L :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K A P, ← IsScalarTower.algebraMap_apply A P L,
      ← IsScalarTower.algebraMap_apply K A L]

private def pol : Submodule P L := Submodule.span P {(1:L)}
private def van : Submodule P L := Submodule.span P {(T 1 : L)}

private theorem pol_iff {z : L} : z ∈ pol ↔ ∃ p : P, algebraMap P L p = z := by
  rw [pol,Submodule.mem_span_singleton]
  simp only [Algebra.smul_def,mul_one]

private theorem van_iff {z : L} : z ∈ van ↔ ∃ p : P, algebraMap P L p * T 1 = z := by
  rw [van,Submodule.mem_span_singleton]
  simp only [Algebra.smul_def]

private theorem van_le_pol : (van (A:=A)) ≤ pol := by
  rw [van,Submodule.span_singleton_le_iff_mem]
  exact pol_iff.mpr ⟨Polynomial.X,Polynomial.toLaurent_X⟩

private theorem coeff_nat (p : P) (n : ℕ) : (algebraMap P L p).coeff (n:ℤ) = p.coeff n := by
  change p.toLaurent.coeff (n:ℤ) = _
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ n

private theorem coeff_neg (p : P) {e : ℤ} (he : e < 0) : (algebraMap P L p).coeff e = 0 := by
  change p.toLaurent.coeff e = _
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m,rfl⟩
  exact (Int.natCast_nonneg m).not_gt he

private theorem pol_of_negative (z : L) (h : ∀ e < 0, z.coeff e = 0) : z ∈ pol := by
  apply pol_iff.mpr
  refine ⟨trunc z,?_⟩
  ext e
  cases e with
  | ofNat n =>
    exact (coeff_nat (trunc z) n).trans rfl
  | negSucc n => rw [coeff_neg _ (Int.negSucc_lt_zero n),h _ (Int.negSucc_lt_zero n)]

private theorem van_of_zero {z : L} (h : z ∈ pol) (hz : z.coeff 0 = 0) : z ∈ van := by
  obtain ⟨p,rfl⟩ := pol_iff.mp h
  have hc : p.coeff 0 = 0 := (coeff_nat p 0).symm.trans hz
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr hc
  apply van_iff.mpr
  refine ⟨q,?_⟩
  rw [hq,map_mul,show algebraMap P L Polynomial.X = T 1 from Polynomial.toLaurent_X,mul_comm]

/-- Each coefficient ideal records whether a regular wedge contains
the distinguished normal basis direction. -/
private def tile (w : ℕ) (s : Fin n ↪o Fin (d+1)) : Submodule P L :=
  if w=0 ∧ (∃ j, s j=0) then van else pol

/-- Coefficient description in a logarithmic frame. -/
def frameWeight (b : Module.Basis (Fin d) A Ω[A⁄K]) (n w : ℕ) : Submodule P (⋀[L]^n Ω[L⁄K]) where
  carrier := { x | ∀ s, formCoordinates (orderedFrame b) n x s ∈ tile (A:=A) w s }
  zero_mem' s := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' hx hy s := by rw [map_add]; exact Submodule.add_mem _ (hx s) (hy s)
  smul_mem' p x hx s := by
    rw [← IsScalarTower.algebraMap_smul L p,map_smul,Pi.smul_apply,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ p (hx s)

private theorem one_coordinate {q : Submodule P L} (b : Module.Basis (Fin d) A Ω[A⁄K]) (i : Fin (d+1))
    (h : ∀ p : P, frameDerivative (orderedFrame b) i (algebraMap P L p) ∈ q)
    {z : Ω[L⁄K]} (hz : z ∈ regularOne (A:=P)) : (orderedFrame b).coord i z ∈ q := by
  let f := ((orderedFrame b).coord i).restrictScalars P
  have hq : regularOne (K:=K) (A:=P) (S:=L) ≤ q.comap f :=
    Submodule.span_le.mpr (fun _ ⟨p,hp⟩ => hp ▸ h p)
  exact hq hz

private theorem regular_poly (b : Module.Basis (Fin d) A Ω[A⁄K]) (i : Fin (d+1))
    {z : Ω[L⁄K]} (hz : z ∈ regularOne (A:=P)) : (orderedFrame b).coord i z ∈ pol := by
  apply one_coordinate b i _ hz
  intro p
  apply pol_of_negative
  intro e he
  induction i using Fin.cases with
  | zero => rw [frameDerivative_normal,coeff_neg p he,zsmul_zero]
  | succ i => rw [frameDerivative_tangent,coeff_neg p he,map_zero]

private theorem regular_van (b : Module.Basis (Fin d) A Ω[A⁄K])
    {z : Ω[L⁄K]} (hz : z ∈ regularOne (A:=P)) : (orderedFrame b).coord 0 z ∈ van := by
  apply one_coordinate b 0 _ hz
  intro p
  apply van_of_zero
  · apply pol_of_negative
    intro e he
    rw [frameDerivative_normal, coeff_neg p he,zsmul_zero]
  · rw [frameDerivative_normal,zero_zsmul]

private theorem ordered_zero (b : Module.Basis (Fin d) A Ω[A⁄K]) : orderedFrame b 0 = dlogT (A:=A) K := by
  simp [orderedFrame]

private theorem log_poly (b : Module.Basis (Fin d) A Ω[A⁄K]) (i : Fin (d+1))
    {z : Ω[L⁄K]} (hz : z ∈ logOne (K:=K) (A:=P) (divisorEquation A)) :
    (orderedFrame b).coord i z ∈ pol := by
  let f := ((orderedFrame b).coord i).restrictScalars P
  have h : logOne (K:=K) (A:=P) (divisorEquation A) ≤ pol.comap f := by
    apply sup_le
    · exact fun _ hr => regular_poly b i hr
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,rfl⟩
      change (orderedFrame b).coord i (dlogT (A:=A) K) ∈ pol
      rw [← ordered_zero b,Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases e : i = 0
      · subst i; simpa only [Finsupp.single_eq_same] using (show (1:L) ∈ pol from pol_iff.mpr ⟨1,map_one _⟩)
      · simp [e]
  exact h hz

private theorem pol_det (M : Matrix (Fin n) (Fin n) L) (h : ∀ i j, M i j ∈ pol) : M.det ∈ pol := by
  choose p hp using (fun i j => pol_iff.mp (h i j))
  let N : Matrix (Fin n) (Fin n) P := Matrix.of p
  have hN : (algebraMap P L).mapMatrix N = M := by
    apply Matrix.ext
    exact hp
  exact pol_iff.mpr ⟨N.det,by rw [RingHom.map_det,hN]⟩

private theorem van_det (M : Matrix (Fin n) (Fin n) L) (j : Fin n)
    (h : ∀ i k, M i k ∈ pol) (hj : ∀ i, M i j ∈ van) : M.det ∈ van := by
  choose q hq using (fun i => van_iff.mp (hj i))
  let col := fun i => algebraMap P L (q i)
  let N := M.updateCol j col
  have hN (i k) : N i k ∈ pol := by
    by_cases e : k = j
    · subst k
      exact pol_iff.mpr ⟨q i, by simp [N,col]⟩
    · simpa [N,Matrix.updateCol_ne e] using h i k
  have hcol : (T 1 : L) • col = fun i => M i j := by
    funext i
    change (T 1 : L) * algebraMap P L (q i) = _
    rw [mul_comm,hq]
  have hh := Matrix.det_updateCol_smul M j (T 1 : L) col
  rw [hcol,Matrix.updateCol_eq_self] at hh
  obtain ⟨p,hp⟩ := pol_iff.mp (pol_det N hN)
  exact van_iff.mpr ⟨p,by rw [hh,hp,mul_comm]⟩

theorem weight_le_frameWeight (b : Module.Basis (Fin d) A Ω[A⁄K]) (n w : ℕ) :
    weight (K:=K) (A:=P) (divisorEquation A) n w ≤ frameWeight b n w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
  intro s
  rw [formCoordinates_wedge,tile]
  have hp (i j) : (orderedFrame b).coord (s j) (a i) ∈ pol := by
    by_cases hi : i ∈ J
    · exact log_poly b _ (hl i hi)
    · exact regular_poly b _ (hr i hi)
  split_ifs with hs
  · obtain ⟨j,hj⟩ := hs.2
    apply van_det _ j hp
    intro i
    have h0 : J = ∅ := Finset.card_eq_zero.mp (by omega)
    change (orderedFrame b).coord (s j) (a i) ∈ van
    rw [hj]
    exact regular_van b (hr i (by simp [h0]))
  · exact pol_det _ hp

private abbrev wedgeBasis (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :=
  ((orderedFrame b).exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm

private theorem basis_wedge (b : Module.Basis (Fin d) A Ω[A⁄K]) (s : Fin n ↪o Fin (d+1)) :
    wedgeBasis b n s = exteriorPower.ιMulti L n (fun j => orderedFrame b (s j)) := by
  simp only [wedgeBasis,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def]

private theorem tangent_regular (b : Module.Basis (Fin d) A Ω[A⁄K]) (i : Fin (d+1)) (hi : i ≠ 0) :
    orderedFrame b i ∈ regularOne (A:=P) := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
  have h (z : Ω[A⁄K]) : map K K A L z ∈ regularOne (A:=P) := by
    have hz := (span_range_derivation K A).ge (show z ∈ ⊤ from trivial)
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      rw [map_D]
      exact Submodule.subset_span ⟨Polynomial.C a, congrArg (D K L) (Polynomial.toLaurent_C a)⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [map_smul,← IsScalarTower.algebraMap_smul P a]
      exact Submodule.smul_mem _ _ hx
  simpa [orderedFrame,Module.Basis.reindex_apply,extendedFrame_some,mapBaseChange_tmul] using h (b j)

private theorem dlog_is_log : dlogT (A:=A) K ∈ logOne (A:=P) (divisorEquation A) :=
  (le_sup_right : _ ≤ logOne (K:=K) (A:=P) (divisorEquation A)) (Submodule.subset_span ⟨(), rfl⟩)

private theorem tangent_basis_mem (b : Module.Basis (Fin d) A Ω[A⁄K]) (s : Fin n ↪o Fin (d+1))
    (hn : ¬ ∃ j, s j = 0) :
    wedgeBasis b n s ∈ weight (A:=P) (divisorEquation A) n 0 := by
  rw [basis_wedge]
  apply Submodule.subset_span
  exact ⟨_,∅,by simp,by simp,fun j _ => tangent_regular b _ (fun e => hn ⟨j,e⟩),rfl⟩

private theorem normal_basis_mem (b : Module.Basis (Fin d) A Ω[A⁄K]) (s : Fin n ↪o Fin (d+1))
    (j : Fin n) (hj : s j=0) :
    wedgeBasis b n s ∈ weight (A:=P) (divisorEquation A) n 1 := by
  rw [basis_wedge]
  apply Submodule.subset_span
  refine ⟨_,{j},by simp,?_,?_,rfl⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi,hj,ordered_zero]
    exact dlog_is_log
  · intro i hi
    exact tangent_regular b _ (fun e => hi (Finset.mem_singleton.mpr (s.injective (e.trans hj.symm))))

private theorem normal_times_T_mem (b : Module.Basis (Fin d) A Ω[A⁄K]) (s : Fin n ↪o Fin (d+1))
    (j : Fin n) (hj : s j = 0) :
    (T 1 : L) • wedgeBasis b n s ∈ weight (A:=P) (divisorEquation A) n 0 := by
  let a := fun i => orderedFrame b (s i)
  let t := (T 1 : L)
  have h : exteriorPower.ιMulti L n (Function.update a j (t • a j)) = t • wedgeBasis b n s := by
    rw [AlternatingMap.map_update_smul,Function.update_eq_self,basis_wedge]
  rw [← h]
  apply Submodule.subset_span
  refine ⟨_,∅,by simp,by simp,?_,rfl⟩
  intro i _
  by_cases e : i=j
  · subst i
    rw [Function.update_self]
    change (T 1 : L) • orderedFrame b (s j) ∈ _
    have he : D K L (T 1) = (T 1:L) • dlogT (A:=A) K := by rw [D_T,one_zsmul]
    rw [hj,ordered_zero,← he]
    exact Submodule.subset_span ⟨Polynomial.X,congrArg (D K L) Polynomial.toLaurent_X⟩
  · rw [Function.update_of_ne e]
    exact tangent_regular b _ (fun h => e (s.injective (h.trans hj.symm)))

/-- The intrinsic logarithmic weight agrees with the polynomial
coefficient lattice on every exterior degree. In weight zero, a normal
component must also be divisible by the boundary equation. -/
theorem weight_eq_frameWeight (b : Module.Basis (Fin d) A Ω[A⁄K]) (n w : ℕ) :
    weight (K:=K) (A:=P) (divisorEquation A) n w = frameWeight b n w := by
  apply le_antisymm (weight_le_frameWeight b n w)
  intro x hx
  let _ := Fintype.ofFinite (Fin n ↪o Fin (d+1))
  rw [← (wedgeBasis b n).sum_equivFun x]
  apply Submodule.sum_mem
  intro s _
  have hz : formCoordinates (orderedFrame b) n x s ∈ tile (A:=A) w s := hx s
  change formCoordinates (orderedFrame b) n x s • wedgeBasis b n s ∈ _
  by_cases hn : ∃ j, s j=0
  · obtain ⟨j,hj⟩ := hn
    by_cases hw : w=0
    · subst w
      have hz' : formCoordinates (orderedFrame b) n x s ∈ van (A:=A) := by simpa [tile,show ∃ i, s i=0 from ⟨j,hj⟩] using hz
      obtain ⟨p,hp⟩ := van_iff.mp hz'
      rw [← hp,← smul_smul,IsScalarTower.algebraMap_smul]
      exact Submodule.smul_mem _ p (normal_times_T_mem b s j hj)
    · have hz' : formCoordinates (orderedFrame b) n x s ∈ pol (A:=A) := by simpa [tile,hw] using hz
      obtain ⟨p,hp⟩ := pol_iff.mp hz'
      rw [← hp,IsScalarTower.algebraMap_smul]
      exact Submodule.smul_mem _ p (weight_mono _ _ (by omega : 1≤w) (normal_basis_mem b s j hj))
  · have hz' : formCoordinates (orderedFrame b) n x s ∈ pol (A:=A) := by simpa [tile,hn] using hz
    obtain ⟨p,hp⟩ := pol_iff.mp hz'
    rw [← hp,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ p (weight_mono _ _ (Nat.zero_le w) (tangent_basis_mem b s hn))

/-- The Laurent coefficients of the tangential and dlog T parts. -/
def expanded (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    (⋀[L]^(n+1) Ω[L⁄K]) ≃ₗ[K] (ℤ →₀ CoordinateForm d (n+1) A) × (ℤ →₀ CoordinateForm d n A) :=
  ((formCoordinates (orderedFrame b) (n+1)).restrictScalars K).trans (splitCoordinates d n)

private theorem coeff_zero_of_van {z : L} (hz : z ∈ van) : z.coeff 0 = 0 := by
  obtain ⟨p,rfl⟩ := van_iff.mp hz
  have e : algebraMap P L p * T 1 = algebraMap P L (p*Polynomial.X) := by
    rw [map_mul,show algebraMap P L Polynomial.X = T 1 from Polynomial.toLaurent_X]
  rw [e]
  exact (coeff_nat (p*Polynomial.X) 0).trans (by simp)

private theorem coeff_neg_of_pol {z : L} (hz : z ∈ pol) (e : ℤ) (he : e < 0) : z.coeff e = 0 := by
  obtain ⟨p,rfl⟩ := pol_iff.mp hz
  exact coeff_neg p he

/-- In every degree, including degree zero, a form is logarithmic exactly
when all of its Laurent coefficients of negative order vanish. -/
theorem logarithmic_iff (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[L]^n Ω[L⁄K]) :
    x ∈ weight (A:=P) (divisorEquation A) n 1 ↔
      ∀ s e, e < 0 → (formCoordinates (orderedFrame b) n x s).coeff e = 0 := by
  rw [weight_eq_frameWeight b]
  constructor
  · intro hx s e he
    have h : formCoordinates (orderedFrame b) n x s ∈ tile 1 s := hx s
    exact coeff_neg_of_pol (by simpa [tile] using h) e he
  · intro h s
    change formCoordinates (orderedFrame b) n x s ∈ tile 1 s
    simpa [tile] using pol_of_negative _ (h s)

/-- The intrinsic weight on the actual Kähler exterior powers has a simple
description on the Laurent coefficients. Both arrays have no principal
parts, and weight zero imposes vanishing of the constant normal coefficient. -/
theorem weight_iff_expanded (b : Module.Basis (Fin d) A Ω[A⁄K]) (n w : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) :
    x ∈ weight (A:=P) (divisorEquation A) (n+1) w ↔
      (∀ e : ℤ, e < 0 → (expanded b n x).1 e = 0 ∧ (expanded b n x).2 e = 0) ∧
      (w=0 → (expanded b n x).2 0 = 0) := by
  rw [weight_eq_frameWeight b (n+1) w]
  let f := formCoordinates (orderedFrame b) (n+1) x
  have hn (s : Fin n ↪o Fin d) : ∃ j, normalTuple s j = 0 := ⟨0,rfl⟩
  constructor
  · intro hx
    have hp (s : Fin (n+1) ↪o Fin (d+1)) : f s ∈ pol := by
      have hs : f s ∈ tile w s := hx s
      unfold tile at hs
      split at hs
      · exact van_le_pol hs
      · exact hs
    refine ⟨fun e he => ⟨funext (fun s => coeff_neg_of_pol (hp (tangentTuple s)) e he),
      funext (fun s => coeff_neg_of_pol (hp (normalTuple s)) e he)⟩,?_⟩
    intro h
    subst w
    funext s
    have hs : f (normalTuple s) ∈ tile 0 (normalTuple s) := hx _
    change (f (normalTuple s)).coeff 0 = 0
    exact coeff_zero_of_van (by simpa [tile,hn s] using hs)
  · rintro ⟨hp,hz⟩ s
    obtain ⟨s,rfl⟩ | ⟨s,rfl⟩ := tuple_cases s
    · have ho : ¬ ∃ i, tangentTuple s i = 0 := by
        rintro ⟨i,hi⟩
        exact Fin.succ_ne_zero _ hi
      change f _ ∈ tile _ _
      rw [tile,if_neg (fun h => ho h.2)]
      apply pol_of_negative
      exact fun e he => congrFun (hp e he).1 s
    · change f _ ∈ tile _ _
      rw [tile]
      have hpol : f (normalTuple s) ∈ pol := pol_of_negative _ (fun e he => congrFun (hp e he).2 s)
      split_ifs with h
      · exact van_of_zero hpol (congrFun (hz h.1) s)
      · exact hpol

/-- Extract the constant normal coefficient as an actual form on the
divisor. This linear map is defined even on Laurent forms of larger pole order. -/
def residue (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    (⋀[L]^(n+1) Ω[L⁄K]) →ₗ[K] (⋀[A]^n Ω[A⁄K]) :=
  (((formCoordinates b n).symm.toLinearMap.restrictScalars K).comp (Finsupp.lapply 0)).comp
    ((LinearMap.snd K _ _).comp (expanded b n).toLinearMap)

theorem residue_coeff (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) :
    formCoordinates b n (residue b n x) = (expanded b n x).2 0 :=
  (formCoordinates b n).apply_symm_apply _

/-- The minus sign is the cohomological degree shift in the residue
complex; geometrically dlog T occurs before the tangential factors. -/
theorem residue_d (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) :
    residue b (n+1) (frameExteriorD (orderedFrame b) (n+1) x) = -frameExteriorD b n (residue b n x) := by
  apply (formCoordinates b (n+1)).injective
  rw [residue_coeff,map_neg]
  change normalCoefficient (formCoordinates (orderedFrame b) (n+2) (frameExteriorD (orderedFrame b) (n+1) x)) 0 =
    -formCoordinates b (n+1) (frameExteriorD b n (residue b n x))
  rw [(exteriorD_laurent_components b x 0).2,zero_zsmul,zero_sub]
  congr 1
  change _ = (formCoordinates b (n+1)) ((formCoordinates b (n+1)).symm _)
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (coordinateD (frameDerivative b)) (residue_coeff b n x).symm

private def logResidue (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    weightSpace (A:=P) (K:=K) (divisorEquation A) (n+1) 1 →ₗ[K] (⋀[A]^n Ω[A⁄K]) :=
  (residue b n).comp (weightSpace (A:=P) (K:=K) (divisorEquation A) (n+1) 1).subtype

private theorem logResidue_kernel (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    (logResidue b n).ker = lowerWeight (K:=K) (A:=P) (divisorEquation A) (n+1) 0 := by
  ext x
  have hp := ((weight_iff_expanded b n 1 x.1).mp x.2).1
  change residue b n x.1 = 0 ↔ x.1 ∈ weight (A:=P) (divisorEquation A) (n+1) 0
  rw [weight_iff_expanded b]
  have he : residue b n x.1 = 0 ↔ (expanded b n x.1).2 0 = 0 := by
    rw [← residue_coeff]
    exact (map_eq_zero_iff _ (formCoordinates b n).injective).symm
  rw [he]
  exact ⟨fun h => ⟨hp,fun _ => h⟩,fun h => h.2 rfl⟩

private theorem logResidue_surjective (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    Function.Surjective (logResidue b n) := by
  intro a
  let y := (expanded b n).symm (0,Finsupp.single 0 (formCoordinates b n a))
  have hy := (expanded b n).apply_symm_apply (0,Finsupp.single (0:ℤ) (formCoordinates b n a))
  have h : y ∈ weight (A:=P) (divisorEquation A) (n+1) 1 := by
    rw [weight_iff_expanded,show expanded b n y = _ from hy]
    refine ⟨fun e he => ⟨rfl,?_⟩,fun h => (Nat.one_ne_zero h).elim⟩
    exact Finsupp.single_eq_of_ne (ne_of_lt he)
  refine ⟨⟨y,h⟩,(formCoordinates b n).injective ?_⟩
  change formCoordinates b n (residue b n y) = _
  rw [residue_coeff,show expanded b n y = _ from hy,Finsupp.single_eq_same]

/-- Residue identifies the actual weight-one associated graded in degree
n+1 with the n-forms on the smooth-coordinate divisor Spec A. -/
def gradedResidueEquiv (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    weightGraded (A:=P) (K:=K) (divisorEquation A) (n+1) 0 ≃ₗ[K] (⋀[A]^n Ω[A⁄K]) :=
  gradedQuotientEquiv (logResidue b n) (logResidue_kernel b n) (logResidue_surjective b n)

/-- The graded equivalence acts on a representative by its residue. -/
theorem gradedResidueEquiv_mk (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ)
    (x : weightSpace (A:=P) (K:=K) (divisorEquation A) (n+1) 1) :
    gradedResidueEquiv b n (Submodule.Quotient.mk x) = residue b n x.1 := rfl

set_option maxRecDepth 4096 in
/-- Intrinsic Poincaré residue is an isomorphism of complexes in positive
exterior degrees, with the usual sign on the shifted divisor complex. -/
theorem gradedResidueEquiv_d (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (n : ℕ) (x : weightGraded (A:=P) (K:=K) (divisorEquation A) (n+1) 0) :
    gradedResidueEquiv b (n+1) (weightGradedD (orderedFrame b) (orderedFrame_commutes b hb)
      (divisorEquation A) (n+1) 0 x) = -frameExteriorD b n (gradedResidueEquiv b n x) := by
  obtain ⟨y⟩ := x
  exact residue_d b n y.1

end
end BinomialPowerSums.LogBoundary.SplitDivisor
