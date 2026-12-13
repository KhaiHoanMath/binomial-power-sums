import BinomialPowerSums.MiddleProjectiveJacobian
import BinomialPowerSums.MiddleProjectiveDixon
import BinomialPowerSums.DixonProperOneForm

/-! # The signed cubic residue on the projective model

On the quadratic branch the inclusion was defined through the second
Weierstrass chart. The global compatible differential restricts to
the negative of the invariant form in this chart. Consequently it
restricts to minus twice the residue on the torus.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open SchemeForms FullAffine ProjectiveModel OpenHypercohomology
open scoped KaehlerDifferential
noncomputable section
attribute [local instance] chart_open
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

section
variable {k : Type} [Field k] [CharZero k] (a b : k)
variable (h : a^2*b = -1) (hΔ : b^3*(1-27*b) ≠ 0)

private instance branch_open : IsOpenImmersion (inclusion a b h) :=
  inclusion_open a b h (by norm_num)

local notation "f" => inclusion a b h
local notation "p" => toBase b
local notation "nz" => parameter_ne_zero a b h

/-- The global regular differential restricted to the signed torus. -/
theorem proper_restrict (ρ : Ω[Coord a⁄k])
    (hρ : ((universal a).onTorus (parameter a b h _)).IsResidue (D k _) ρ) :
    (omegaSheaf p).obj.map (homOfLE (show f ''ᵁ ⊤ ≤ ⊤ from le_top)).op
      (properInvariantForm b nz hΔ) =
      regularize p (f ''ᵁ ⊤) (pullOne (chartCoordinates p f (inclusion_over a b h))
        (-((2:Coord a) • ρ))) := by
  let g := chartMap b false nz
  let α := projection a b h
  let j := Spec.map (CommRingCat.ofHom α.toRingHom)
  let W := f ''ᵁ ⊤
  let U := chartOpen b nz false
  have hWU : W ≤ U := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨j x,trivial,rfl⟩
  let i : W ⟶ U := homOfLE hWU
  let φ := chartCoordinates p f (inclusion_over a b h)
  have e : (2:Coord a) • ρ = pullOne α (invariantForm b hΔ) :=
    ((universal a).residue_value_iff b hΔ (parameter a b h _) ρ).mp hρ
  let w := chartForm b nz hΔ false
  have hw : (omegaPresheaf p).map i.op w = pullOne φ (-((2:Coord a) • ρ)) := by
    change pullOne _ (-pullOne (chartCoordinateMap b nz false) _) = _
    rw [e,map_neg,map_neg,← pullOne_comp,
      chartCoordinates_restrict p α g f _ (inclusion_over a b h) rfl i,pullOne_comp]
  have hr : (omegaSheaf p).obj.map i.op (regularize p U w) =
      regularize p W (pullOne φ (-((2:Coord a) • ρ))) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (regularize_restrict p i)) w).symm.trans
      (congrArg (fun ω => regularize p W ω) hw)
  rw [← hr]
  have ht := congrArg ((omegaSheaf p).obj.map i.op)
    (properInvariantForm_restrict b nz hΔ false)
  erw [← ModuleCat.comp_apply,← Functor.map_comp] at ht
  exact ht

/-- Compatibility of the corresponding classes in degree one. -/
theorem proper_class_restrict (ρ : Ω[Coord a⁄k])
    (hρ : ((universal a).onTorus (parameter a b h _)).IsResidue (D k _) ρ) :
    restrict (boundedCurve p) (homOfLE (show f ''ᵁ ⊤ ≤ ⊤ from le_top)) 1
      (properInvariantClass b nz hΔ) =
      regularFormClass p _ (regularize p (f ''ᵁ ⊤) (pullOne (chartCoordinates p f
        (inclusion_over a b h)) (-((2:Coord a) • ρ)))) := by
  have hr := regularFormClass_restrict p (homOfLE (show f ''ᵁ ⊤ ≤ ⊤ from le_top))
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) (properInvariantForm b nz hΔ)
  exact e.trans (congrArg (fun w => (regularFormClass p (f ''ᵁ ⊤)) w)
    (proper_restrict a b h hΔ ρ hρ))

end

section
variable {k : Type} [Field k]

private theorem both_units {R : Type} [CommRing R] [Algebra k R] {u v : R}
    (h : u*v=1) {M : Submodule R Ω[R⁄k]} (hm : v • D k R u ∈ M) :
    D k R u ∈ M ∧ D k R v ∈ M := by
  have hv := congrArg (D k R) h
  rw [Derivation.leibniz,Derivation.map_one_eq_zero] at hv
  have h₁ := M.smul_mem u hm
  have h₂ := M.smul_mem v (show u • D k R v ∈ M by
    rw [eq_neg_of_add_eq_zero_left hv]
    exact M.neg_mem hm)
  rw [← mul_smul,h,one_smul] at h₁
  rw [← mul_smul,mul_comm,h,one_smul] at h₂
  exact ⟨h₁,h₂⟩

/-- The residue generates the entire module of relative one-forms,
including along the ramification loci of both projections. -/
theorem residue_spans (z : k) (ρ : Ω[TorusRing z⁄k])
    (hρ : (torus z).IsResidue (D k _) ρ) : Submodule.span (TorusRing z) {ρ} = ⊤ := by
  let M := Submodule.span (TorusRing z) {ρ}
  have hm : ρ ∈ M := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hu,hui⟩ := both_units (k:=k) (M:=M) (torus z).hu
    (by rw [hρ.1]; exact M.smul_mem _ hm)
  obtain ⟨hv,hvi⟩ := both_units (k:=k) (M:=M) (torus z).hv
    (by rw [hρ.2]; exact M.neg_mem (M.smul_mem _ hm))
  let φ := Ideal.Quotient.mkₐ k (torusIdeal z)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation k (TorusRing z),Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  obtain ⟨p,rfl⟩ : ∃ p, φ p = a := Ideal.Quotient.mk_surjective a
  change D k _ (φ p) ∈ M
  induction p using MvPolynomial.induction_on with
  | C a =>
    change D k _ (φ (algebraMap k _ a)) ∈ M
    rw [φ.commutes,Derivation.map_algebraMap]
    exact M.zero_mem
  | add p q hp hq => simpa only [map_add] using M.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,Derivation.leibniz]
    refine M.add_mem (M.smul_mem _ ?_) (M.smul_mem _ hp)
    fin_cases i
    · exact hu
    · exact hv
    · exact hui
    · exact hvi

end

section

variable {k : Type} [Field k] (l : Type) [Field l] [Algebra k l]
    {R : Type} [CommRing R] [Algebra k R] [Algebra l R] [IsScalarTower k l R]
    (z : k) (Q : TorusPoint (algebraMap k R z))

/-- Pullback of relative differentials from the original torus,
allowing an extension of scalars. -/
def pullResidue (ρ : Ω[TorusRing z⁄k]) : Ω[R⁄l] :=
  letI := (ofTorus z Q).toAlgebra
  letI := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=TorusRing z) (A:=R)
    (ofTorus z Q).comp_algebraMap.symm
  KaehlerDifferential.map k l (TorusRing z) R ρ

private theorem pull_smul (a : TorusRing z) (ρ : Ω[TorusRing z⁄k]) :
    pullResidue l z Q (a • ρ) = ofTorus z Q a • pullResidue l z Q ρ := by
  let := (ofTorus z Q).toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=TorusRing z) (A:=R)
    (ofTorus z Q).comp_algebraMap.symm
  change KaehlerDifferential.map k l (TorusRing z) R (a • ρ) = _
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul R a _).symm

private theorem pull_D (a : TorusRing z) :
    pullResidue l z Q (D k _ a) = D l _ (ofTorus z Q a) := by
  let := (ofTorus z Q).toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=TorusRing z) (A:=R)
    (ofTorus z Q).comp_algebraMap.symm
  exact map_D k l (TorusRing z) R a

private theorem pull_neg (ρ : Ω[TorusRing z⁄k]) :
    pullResidue l z Q (-ρ) = -pullResidue l z Q ρ := by
  let := (ofTorus z Q).toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=TorusRing z) (A:=R)
    (ofTorus z Q).comp_algebraMap.symm
  exact map_neg (KaehlerDifferential.map k l (TorusRing z) R) ρ

/-- Naturality of the signed residue along maps into the torus,
in particular along the quadratic presentation of the signed hypersurface. -/
theorem isResidue_pull (ρ : Ω[TorusRing z⁄k]) (hρ : (torus z).IsResidue (D k _) ρ) :
    Q.IsResidue (D l R) (pullResidue l z Q ρ) := by
  have hu := congrArg (pullResidue l z Q) hρ.1
  have hv := congrArg (pullResidue l z Q) hρ.2
  rw [TorusPoint.IsResidue]
  simp only [pull_neg,pull_smul,pull_D,TorusPoint.jacU_eq,TorusPoint.jacV_eq,
    TorusPoint.branch,map_neg,map_mul,map_ofNat,map_add,map_sub,map_one,
    AlgHom.commutes,ofTorus_u,ofTorus_v,ofTorus_ui,ofTorus_vi] at hu hv ⊢
  exact ⟨hu,hv⟩

end

/-- The generic hypersurface over ℚ(z) carries a unique signed residue,
identified with half the Dixon differential by the rational map to the cubic. -/
theorem signed_cubic_residue :
    (∃! ρ : Ω[Hypersurface⁄K], (torus z).IsResidue (D K Hypersurface) ρ) ∧
    ∀ ρ : Ω[Hypersurface⁄K], (torus z).IsResidue (D K Hypersurface) ρ ↔
      (2:Hypersurface) • ρ = FullAffine.value z Affine.generic_discriminant
        ((torus z).onBranch.X _) ((torus z).onBranch.Y _)
        ((torus z).onBranch.weierstrass (torus z).branch_equation) :=
  ⟨unique_residue z Affine.generic_discriminant (torus z),
    residue_iff z Affine.generic_discriminant (torus z)⟩

local notation "ι" => inclusion d t branch_relation
local notation "π" => toBase t

/-- The residue from the original ℚ(z)-algebra gives the signed
restriction of the regular degree-one class on the projective cubic
over its quadratic field of constants. -/
theorem signed_residue_class (ρ : Ω[Hypersurface⁄K])
    (hρ : (torus z).IsResidue (D K Hypersurface) ρ) :
    restrict (boundedCurve π) (homOfLE (show ι ''ᵁ ⊤ ≤ ⊤ from le_top)) 1
      (properInvariantClass t (parameter_ne_zero d t branch_relation) discriminant_ne) =
      regularFormClass π _ (regularize π (ι ''ᵁ ⊤) (pullOne (chartCoordinates π ι
        (inclusion_over d t branch_relation)) (-((2:Branch) •
          pullResidue L z ((universal d).onTorus branch_equation) ρ)))) :=
  proper_class_restrict d t branch_relation discriminant_ne _
    (isResidue_pull L z ((universal d).onTorus branch_equation) ρ hρ)

end
end BinomialPowerSums.DixonElliptic.SignedTorus
