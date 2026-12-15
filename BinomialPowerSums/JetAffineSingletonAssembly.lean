import BinomialPowerSums.JetAffineIndices

/-!
# Reassembling the homogeneous and inhomogeneous rows

For one label, independence of the prescribed homogeneous derivatives
and full independence of the other rows over the homogeneous field
imply the prescribed transcendence basis. This compares the exact
indices, including the parity and successive-column corrections.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance (priority := 2200) fieldBase (S : IntermediateField K L) : Algebra K S :=
  S.toSubalgebra.algebra
local instance (priority := 2201) fieldModule (S : IntermediateField K L) : Module K S :=
  @Algebra.toModule K S _ _ (fieldBase S)
local instance (priority := 2200) fieldTower (S : IntermediateField K L) :
    IsScalarTower K S L := IntermediateField.isScalarTower_mid' S


variable (f : Label)

private abbrev TaylorJets := Σ j : TaylorIndex f, Fin (jetLength (taylorSlot f j))

private abbrev SplitJets := (highRows f × Fin f.order) ⊕ TaylorJets f

private def tagged : SplitJets f → ℕ × ℕ
  | .inl p => (p.1.val.val,p.2.val)
  | .inr p => (p.1.val,p.2.val)

private def values : SplitJets f → L :=
  Sum.elim (fun p => jet (f.companion p.1.val) p.2.val)
    (fun p => derivatives (taylorSlot f p.1) p.2.val)

private theorem split_exists (p : JetIndex {f}) :
    ∃ q : SplitJets f, tagged f q = (p.1.2.val,p.2.val) ∧
      values f q = (jetTuple {f} p).val := by
  obtain ⟨⟨⟨g,hg⟩,j⟩,d⟩ := p
  have he : g = f := hg
  subst g
  change Fin f.width at j
  by_cases hj : j.val < f.homogeneous
  · let i : TaylorIndex f := ⟨j.val,by rw [taylor_count]; exact hj⟩
    exact ⟨.inr ⟨i,d⟩,rfl,rfl⟩
  · have hd : d.val < f.order := by
      have hn : d.val < f.depth j := d.isLt
      rwa [Label.depth,if_neg hj] at hn
    exact ⟨.inl (⟨j,le_of_not_gt hj⟩,⟨d.val,hd⟩),rfl,rfl⟩

/-- Concatenate the actual homogeneous and inhomogeneous derivative lists. -/
theorem singleton_assembly (hg : f.classicalImage)
    (hh : AlgebraicIndependent (lowField f) (fun p : highRows f × Fin f.order =>
      jet (f.companion p.1.val) p.2.val)) :
    AlgebraicIndependent K (jetTuple {f}) := by
  have hv : AlgebraicIndependent K (values f) := by
    apply (homogeneous_jets_independent f hg).sumElim_of_tower (S := lowField f) _ hh
    rintro _ ⟨p,rfl⟩
    have hm : derivatives (taylorSlot f p.1) p.2.val ∈ lowField f :=
      IntermediateField.subset_adjoin _ _
        ⟨taylorIndex f p.1,by change p.1.val < f.homogeneous; rw [← taylor_count]; exact p.1.isLt,
          p.2.val,rfl⟩
    exact ⟨⟨_,hm⟩,rfl⟩
  choose e he hv' using split_exists f
  have hi : Function.Injective e := by
    rintro ⟨⟨⟨a,ha⟩,j⟩,d⟩ ⟨⟨⟨b,hb⟩,k⟩,l⟩ hab
    have heq := congrArg (tagged f) hab
    rw [he,he] at heq
    have h : b = a := Eq.trans (show b = f from hb) (show a = f from ha).symm
    subst h
    obtain ⟨hj,hd⟩ := Prod.mk.inj heq
    have h' : j = k := Fin.ext hj
    subst k
    have he : d = l := Fin.ext hd
    rw [he]
  apply AlgebraicIndependent.of_comp (jetField {f}).val
  rw [show ⇑(jetField {f}).val ∘ jetTuple {f} = values f ∘ e from funext fun i => (hv' i).symm]
  exact hv.comp e hi

end
end BinomialPowerSums.CompanionJets
