import BinomialPowerSums.KatzCechContraction
import BinomialPowerSums.KatzCechExact

/-!
# The augmentation is a quasi-isomorphism for every open cover

The vertex homotopy computes cohomology directly on sections over the
basis of opens lying in one of the cover members. Sheafification is
exact there, and its counit identifies the result with the original
morphism of sheaf complexes.
-/

namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X : TopCat.{0}} {σ : Type} [LinearOrder σ]
variable (U : σ → Opens X) (A : Cx X) (V : Opens X)

private instance ev_preservesZero : (ev V).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

theorem aug_quasiIso_on (j : σ) (hj : V ≤ U j) :
    QuasiIso (((ev V).mapHomologicalComplex (.up ℤ)).map (aug U A)) := by
  constructor
  intro i
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1,by omega⟩
  rw [quasiIsoAt_iff' _ n (n+1) (n+1+1) ((ComplexShape.up ℤ).prev_eq' rfl)
    ((ComplexShape.up ℤ).next_eq' rfl)]
  apply moduleCat_quasiIso_of_cycles
  · intro a _ b hb
    change ((total U A).d n (n+1)).hom.app (op V) b = augRows U A (n+1) V a at hb
    rw [total_d] at hb
    change d U A n V b = augRows U A (n+1) V a at hb
    refine ⟨vertex U A n V j b,?_⟩
    exact (vertex_d U A n V j hj b).symm.trans
      ((congrArg (vertex U A (n+1) V j) hb).trans (vertex_aug U A (n+1) V j hj a))
  · intro z hz
    change ((total U A).d (n+1) (n+1+1)).hom.app (op V) z = 0 at hz
    rw [total_d] at hz
    change d U A (n+1) V z = 0 at hz
    refine ⟨vertex U A (n+1) V j z,?_,contract U A n V j z,?_⟩
    · change (A.d (n+1) (n+1+1)).hom.app (op V) (vertex U A (n+1) V j z) = 0
      rw [← vertex_d U A (n+1) V j hj,hz,map_zero]
    · change ((total U A).d n (n+1)).hom.app (op V) (contract U A n V j z) +
        ((aug U A).f (n+1)).hom.app (op V) (vertex U A (n+1) V j z) = z
      rw [total_d]
      have h := d_contract U A n V j hj z
      rw [hz,contract_zero,add_zero] at h
      exact h

private abbrev pre (X : TopCat.{0}) := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
private abbrev shf (X : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
private instance pre_preservesZero (X : TopCat.{0}) : (pre X).PreservesZeroMorphisms :=
  ⟨fun _ _ => rfl⟩

private def counitIso (A : Cx X) :
    ((shf X).mapHomologicalComplex (.up ℤ)).obj
      (((pre X).mapHomologicalComplex (.up ℤ)).obj A) ≅ A := by
  let a := (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).counit
  exact HomologicalComplex.Hom.isoOfComponents (fun n => asIso (a.app (A.X n)))
    (fun i j _ => (a.naturality (A.d i j)).symm)

theorem quasiIso_of_basis {ι : Type} (B : ι → Opens X) (hB : Opens.IsBasis (Set.range B))
    {A A' : Cx X} (f : A ⟶ A')
    (h : ∀ i, QuasiIso (((ev (B i)).mapHomologicalComplex (.up ℤ)).map f)) : QuasiIso f := by
  let : (pre X).PreservesZeroMorphisms := pre_preservesZero X
  let g := ((pre X).mapHomologicalComplex (.up ℤ)).map f
  let a := (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).counit
  let g' := ((shf X).mapHomologicalComplex (.up ℤ)).map g
  have hg' : QuasiIso g' := BasisSheafification.quasiIso_of_basis B hB g h
  apply (quasiIso_iff_of_arrow_mk_iso g' f _).mp hg'
  refine Arrow.isoMk (counitIso A) (counitIso A') ?_
  apply HomologicalComplex.hom_ext
  intro i
  exact (a.naturality (f.f i)).symm

/-- Any cover computes the given complex up to quasi-isomorphism in sheaves.
No finite-dimensionality, boundedness or separation hypothesis is needed. -/
theorem aug_quasiIso (hU : iSup U = ⊤) : QuasiIso (aug U A) := by
  let B := {V : Opens X // ∃ j, V ≤ U j}
  apply quasiIso_of_basis (fun V : B => V.val)
  · apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    have hx' : x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx'
    exact ⟨W ⊓ U j,⟨⟨_,j,inf_le_right⟩,rfl⟩,⟨hx,hj⟩,inf_le_left⟩
  · intro V
    obtain ⟨j,hj⟩ := V.prop
    exact aug_quasiIso_on U A V.val j hj

end
end BinomialPowerSums.KatzCech
