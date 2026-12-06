import BinomialPowerSums.AffineCechLifting

/-! # Čech exactness on the entire distinguished basis

A cover of a distinguished open D(b) becomes a standard affine cover after
localizing the base ring at b. On every nonempty intersection this base change
preserves the section ring, since b is a unit there. The resulting isomorphisms
commute with restrictions. Applying them in the frame of relative forms computes
positive Čech cohomology on every such cover.
-/

namespace BinomialPowerSums.AffineCech

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R ι : Type*} [CommRing R] (b : R) (f : ι → R)

private abbrev overBase := fun i => algebraMap R (Localization.Away b) (f i)

private theorem denominator_overBase {p : ℕ} (s : Fin p → ι) :
    denominator (overBase b f) s = algebraMap R _ (denominator f s) := by
  simp [denominator, overBase]

private abbrev Frac {p : ℕ} (s : Fin p → ι) := Localization.Away (denominator (overBase b f) s)
private abbrev Sec {p : ℕ} (s : Fin p → ι) := (Spec.structureSheaf R).obj.obj (op (chart f s))

private theorem frac_away {p : ℕ} (s : Fin p → ι) :
    IsLocalization.Away (b * denominator f s) (Frac b f s) := by
  unfold Frac
  rw [denominator_overBase]
  infer_instance

private theorem sec_away {p : ℕ} (h : (⨆ i, PrimeSpectrum.basicOpen (f i)) ≤ PrimeSpectrum.basicOpen b)
    (s : Fin (p+1) → ι) : IsLocalization.Away (b * denominator f s) (Sec f s) := by
  apply IsLocalization.Away.mul_of_isUnit'
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := Sec f s) (f := denominator f s) (g := b)).mp
  apply le_trans _ ((le_iSup (fun i => PrimeSpectrum.basicOpen (f i)) (s 0)).trans h)
  rw [← factor f s 0, PrimeSpectrum.basicOpen_mul]
  exact inf_le_left

private def basisRingEquiv {p : ℕ} (h : (⨆ i, PrimeSpectrum.basicOpen (f i)) ≤ PrimeSpectrum.basicOpen b)
    (s : Fin (p+1) → ι) : Frac b f s ≃ₐ[R] Sec f s := by
  let := frac_away b f s
  let := sec_away b f h s
  exact IsLocalization.algEquiv (Submonoid.powers (b * denominator f s)) _ _

private theorem basisRingEquiv_res {p : ℕ} (h : (⨆ i, PrimeSpectrum.basicOpen (f i)) ≤ PrimeSpectrum.basicOpen b)
    (s : Fin (p+2) → ι) (i : Fin (p+2)) (z : Frac b f (i.removeNth s)) :
    basisRingEquiv b f h s (dropMap (overBase b f) s i z) =
      restrictSection f s i (basisRingEquiv b f h (i.removeNth s) z) := by
  let := frac_away b f (i.removeNth s)
  apply DFunLike.congr_fun (f := (basisRingEquiv b f h s).toRingHom.comp (dropMap (overBase b f) s i))
    (g := (restrictSection f s i).comp (basisRingEquiv b f h (i.removeNth s)).toRingHom) _ z
  apply IsLocalization.ringHom_ext (Submonoid.powers (b * denominator f (i.removeNth s)))
  ext a
  change basisRingEquiv b f h s (dropMap (overBase b f) s i (algebraMap R _ a)) =
    restrictSection f s i (basisRingEquiv b f h (i.removeNth s) (algebraMap R _ a))
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R (Localization.Away b) (Frac b f (i.removeNth s)),
    dropMap_algebraMap, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  rfl

private theorem cover_overBase (h : (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b) :
    (⨆ i, PrimeSpectrum.basicOpen (overBase b f i)) = ⊤ := by
  apply top_unique
  intro x _
  have hx : PrimeSpectrum.comap (algebraMap R (Localization.Away b)) x ∈ PrimeSpectrum.basicOpen b :=
    x.asIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit b)
  rw [← h, Opens.mem_iSup] at hx
  obtain ⟨i,hi⟩ := hx
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

private def basisCochainEquiv (p : ℕ)
    (h : (⨆ i, PrimeSpectrum.basicOpen (f i)) ≤ PrimeSpectrum.basicOpen b) :
    Cochain (overBase b f) (p+1) ≃ SectionCochain f (p+1) :=
  Equiv.piCongrRight fun s => (basisRingEquiv b f h s).toEquiv

private theorem basisCochainEquiv_d (p : ℕ)
    (h : (⨆ i, PrimeSpectrum.basicOpen (f i)) ≤ PrimeSpectrum.basicOpen b)
    (z : Cochain (overBase b f) (p+1)) :
    basisCochainEquiv b f (p+1) h (differential (overBase b f) z) =
    sectionD f (basisCochainEquiv b f p h z) := by
  funext s
  change basisRingEquiv b f h s (∑ i, _ * _) = ∑ i, _ * _
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, basisRingEquiv_res]
  rfl

/-- On a finite distinguished cover of D(b), every positive-degree cocycle
of the structure sheaf has a primitive in sections over that same cover. -/
theorem principal_section_cocycle_is_boundary [Fintype ι] (p : ℕ)
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b)
    (z : SectionCochain f (p+2)) (hz : sectionD f z = 0) :
    ∃ w : SectionCochain f (p+1), sectionD f w = z := by
  obtain ⟨x,rfl⟩ := (basisCochainEquiv b f (p+1) cover.le).surjective z
  have hc : differential (overBase b f) x = 0 := by
    apply (basisCochainEquiv b f (p+2) cover.le).injective
    rw [basisCochainEquiv_d, hz]
    funext s
    exact (map_zero (basisRingEquiv b f cover.le s)).symm
  obtain ⟨y,hy⟩ := cocycle_is_boundary (overBase b f)
    (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp (cover_overBase b f cover)) x hc
  exact ⟨basisCochainEquiv b f p cover.le y, by rw [← basisCochainEquiv_d, hy]⟩

end
end BinomialPowerSums.AffineCech

namespace BinomialPowerSums.AffineCechLifting

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AffineCech AffineRegular RelativeTopDeRham RelativeFormFaces RelativeSheafCech
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {K ι : Type u} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)
variable (f : ι → OpenRing B)

private theorem sectionD_scalar {n : ℕ} (a : OpenRing B)
    (v : SectionCochain f n) (s : Fin (n+1) → ι) :
    sectionD f (fun t => algebraMap _ _ a * v t) s =
      algebraMap _ _ a * sectionD f v s := by
  change (∑ i, _ * restrictSection f s i (_ * _)) = _ * ∑ i, _ * _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, show restrictSection f s i (algebraMap _ _ a) = algebraMap _ _ a from rfl]
  ring

variable {f}

/-- Every positive Čech cocycle of the relative form sheaf is a boundary
on a finite distinguished cover of any distinguished open of the original chart. -/
theorem chart_principal_cocycles (q : ℕ) (b : OpenRing B) (f : ι → OpenRing B) [Fintype ι]
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b) (p : ℕ)
    (a : Row (chartFormTerm B q) f (p+2)) (ha : differential (chartFormTerm B q) f a = 0) :
    ∃ w : Row (chartFormTerm B q) f (p+1), differential (chartFormTerm B q) f w = a := by
  let L {m : ℕ} (s : Fin m → ι) := (Spec.structureSheaf (OpenRing B)).obj.obj (op (chart f s))
  let e {m : ℕ} (s : Fin m → ι) := relativeWedgeEquiv B (Submonoid.powers (denominator f s)) (L s) q
  let a' : WedgeCochain B f q (p+2) := fun s => ⟨(a s).1, (chart_mem_iff B f s _).mp (a s).2⟩
  let u (w : Fin q ↪o Fin (t+c)) : SectionCochain f (p+2) := fun s => (e s).symm (a' s) w
  have hu (w : Fin q ↪o Fin (t+c)) (s : Fin (p+2) → ι) :
      algebraMap (OpenRing B) (L s) (wedgeFactor B w) * u w s = (a s).1 w :=
    congrArg (fun v : relativeWedgeModule B (L s) q => v.1 w) ((e s).apply_symm_apply (a' s))
  have hclosed (w : Fin q ↪o Fin (t+c)) : sectionD f (u w) = 0 := by
    funext s
    apply (localized_wedgeFactor_regular B (Submonoid.powers (denominator f s)) (L s) w).left
    change algebraMap (OpenRing B) (L s) (wedgeFactor B w) * sectionD f (u w) s = _ * 0
    rw [← sectionD_scalar B f, mul_zero, show (fun z => algebraMap _ _ (wedgeFactor B w) * u w z) =
      (fun z => (a z).1 w) from funext (hu w)]
    change horizontal f (p+2) q (forget B f (p+2) q a) w s = 0
    rw [← forget_h]
    change (forget B f (p+3) q (differential (chartFormTerm B q) f a)) w s = 0
    rw [ha,map_zero]
    rfl
  choose v hv using fun w => principal_section_cocycle_is_boundary b f p cover (u w) (hclosed w)
  let g (s : Fin (p+1) → ι) := e s (fun w => v w s)
  let y : Row (chartFormTerm B q) f (p+1) := fun s => ⟨(g s).1, (chart_mem_iff B f s _).mpr (g s).2⟩
  refine ⟨y,?_⟩
  apply forget_injective B f
  change forget B f (p+2) q (h B f (p+1) q y) = _
  rw [forget_h]
  funext w s
  change sectionD f (fun z => algebraMap _ _ (wedgeFactor B w) * v w z) s = (a s).1 w
  rw [sectionD_scalar, hv w]
  exact hu w s

end
end BinomialPowerSums.AffineCechLifting
