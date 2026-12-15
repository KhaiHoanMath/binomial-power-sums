import BinomialPowerSums.KatzCoherentSections
import BinomialPowerSums.KatzTwistCoherent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A local generator gives a map from a negative twist

On the chart based at i, the Laurent monomial w of degree -n acts on
the extended section through the degree-zero monomial w + n eᵢ.
-/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [Fintype σ] [LinearOrder σ] [CommRing R]
variable {F G : Presheaf σ R} {s t : Finset σ} {a b : σ → ℤ} {i j : σ}

def normalize (n : ℕ) (i : σ) (w : σ → ℤ) := w - Pi.single i (-(n : ℤ))

omit [Fintype σ] in
theorem normalize_ratio (n : ℕ) (i j : σ) (w : σ → ℤ) :
    normalize n i w + n • ratio i j = normalize n j w := by
  have hh (k : σ) : (Pi.single k (-(n : ℤ)) : σ → ℤ) = -(n • Pi.single k (1 : ℤ)) := by
    funext l
    by_cases h : l = k <;> simp [h]
  rw [normalize,normalize,hh,hh,ratio,smul_sub]
  abel

variable {n : ℕ} {w : σ → ℤ}
theorem admissible_normalize (hi : i ∈ s) (hw : Allowed (-(n : ℤ)) s w) :
    Admissible s (normalize n i w) := by
  constructor
  · simp only [normalize,Pi.sub_apply,sum_sub_distrib,hw.2.1,(allowed_power _ i).2.1,sub_self]
  intro k hk
  have hki : k ≠ i := by rintro rfl; exact hk hi
  rw [normalize,Pi.sub_apply,Pi.single_eq_of_ne hki _,sub_zero]
  exact le_of_not_gt (mt (hw.2.2 k) hk)

namespace Action
variable (A : Action F) (n : ℕ) (y : ∀ s : Patch σ, F.M s.val)

def sectionMap (s : Finset σ) : (twist R σ (-(n : ℤ))).M s →ₗ[R] F.M s := by
  classical
  exact (Finsupp.linearCombination R fun w : σ → ℤ =>
    if hs : s.Nonempty then A.act s (normalize n (vertex ⟨s,hs⟩) w) (y ⟨s,hs⟩) else 0).comp
      (chart R (-(n : ℤ)) s).subtype

theorem sectionMap_monomial (hw : Allowed (-(n : ℤ)) s w) :
    A.sectionMap n y s (monomial R hw) =
      A.act s (normalize n (vertex ⟨s,hw.1⟩) w) (y ⟨s,hw.1⟩) := by
  classical
  change (Finsupp.linearCombination R fun w : σ → ℤ =>
    if hs : s.Nonempty then A.act s (normalize n (vertex ⟨s,hs⟩) w) (y ⟨s,hs⟩) else 0)
      (Finsupp.single w (1 : R)) = _
  rw [Finsupp.linearCombination_single,dif_pos hw.1,one_smul]

theorem sectionMap_natural (h : A.Agrees n y) (hst : s ⊆ t) :
    (A.sectionMap n y t).comp ((twist R σ (-(n : ℤ))).res hst) =
      (F.res hst).comp (A.sectionMap n y s) := by
  apply LinearMap.ext_on (monomial_span R (-(n : ℤ)) s)
  rintro _ ⟨w,hw,rfl⟩
  let p : Patch σ := ⟨s,hw.1⟩
  let q : Patch σ := ⟨t,hw.1.mono hst⟩
  have ha := admissible_normalize (vertex_mem p) hw
  have hb := admissible_ratio (hst (vertex_mem p)) (vertex q)
  change A.sectionMap n y t (monomial R (hw.mono hst)) =
    F.res hst (A.sectionMap n y s (monomial R hw))
  rw [sectionMap_monomial,sectionMap_monomial,
    ←A.nat ha,h p q hst,←A.add (ha.mono hst) (hb.nsmul n),normalize_ratio]

variable {A n y}
def ofSection (h : A.Agrees n y) : Presheaf.Hom (twist R σ (-(n : ℤ))) F where
  app := A.sectionMap n y
  natural hst x := DFunLike.congr_fun (A.sectionMap_natural n y h hst) x

theorem ofSection_compatible (h : A.Agrees n y) :
    (twistAction R σ (-(n : ℤ))).Compatible A (ofSection h) := by
  intro s a ha x
  suffices he : (A.sectionMap n y s).comp ((twistAction R σ (-(n : ℤ))).act s a) =
      (A.act s a).comp (A.sectionMap n y s) from DFunLike.congr_fun he x
  apply LinearMap.ext_on (monomial_span R (-(n : ℤ)) s)
  rintro _ ⟨w,hw,rfl⟩
  have haw : Allowed (-(n : ℤ)) s (a+w) := add_comm w a ▸ hw.add ha
  have hb := admissible_normalize (vertex_mem (⟨s,hw.1⟩ : Patch σ)) hw
  change A.sectionMap n y s ((twistAction R σ (-(n : ℤ))).act s a (monomial R hw)) =
    A.act s a (A.sectionMap n y s (monomial R hw))
  rw [act_monomial ha hw haw,
    sectionMap_monomial,sectionMap_monomial,←A.add ha hb,normalize,normalize,add_sub_assoc]

theorem ofSection_point (h : A.Agrees n y) (j : σ) :
    (ofSection h).app {j} (monomial R (allowed_power (-(n : ℤ)) j)) = y (point j) := by
  change A.sectionMap n y {j} _ = _
  rw [sectionMap_monomial]
  change A.act {j} (normalize n (vertex (point j)) (Pi.single j (-(n : ℤ)))) (y (point j)) = _
  rw [vertex_point,normalize,sub_self,A.one]

/-- Every local section is in the image of a twist, under a map defined on
the entire diagram and respecting the Laurent monomial actions. -/
theorem twist_through_point (hA : A.Coherent) (j : σ) (x : F.M {j}) :
    ∃ d : ℤ, ∃ f : Presheaf.Hom (twist R σ d) F,
      (twistAction R σ d).Compatible A f ∧ x ∈ LinearMap.range (f.app {j}) := by
  obtain ⟨n,y,h,hy⟩ := extend_section hA j x
  exact ⟨_,ofSection h,ofSection_compatible h,_,(ofSection_point h j).trans hy⟩

end Action

end
end BinomialPowerSums.KatzCoherent
