import BinomialPowerSums.KatzTwistSigns
import Mathlib.Algebra.Homology.Additive
import BinomialPowerSums.VectorSheafFamily

/-!
# Ordered Čech cochains with coefficients in a complex of vector sheaves

We take products indexed by nonempty finite subsets of the ordered cover.
A face of cardinality `p+1` carries the cochains in degree `n-p` on its
intersection. Sections are defined on arbitrary open sets, so this also
gives an explicit model for the sheaf totalization.
-/

namespace BinomialPowerSums.KatzCech
noncomputable section
open CategoryTheory TopologicalSpace Opposite KatzTwist Finset

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {X : TopCat.{0}} {σ : Type}

abbrev Sh (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℚ)
abbrev Cx (X : TopCat.{0}) := CochainComplex (Sh X) ℤ

abbrev Cell (σ : Type) := {s : Finset σ // s.Nonempty}

def deg (s : Cell σ) : ℕ := s.val.card - 1

variable (U : σ → Opens X)

def region (s : Finset σ) : Opens X := ⨅ i ∈ s, U i

def meet (s : Cell σ) : Opens X := region U s.val

theorem region_anti {s t : Finset σ} (h : s ⊆ t) : region U t ≤ region U s :=
  le_iInf₂ fun i hi => iInf₂_le i (h hi)

variable (A : Cx X) (n : ℤ) (V : Opens X)

abbrev Sec (k : ℤ) (W : Opens X) := (A.X k).obj.obj (op W)

abbrev Row := ∀ s : Cell σ, Sec A (n - deg s) (V ⊓ meet U s)

/-- Restrict cochains to an open. -/
def res {V W : Opens X} (h : W ≤ V) : Row U A n V →ₗ[ℚ] Row U A n W :=
  LinearMap.pi fun s =>
    (((A.X (n - deg s)).obj.map
      (homOfLE (inf_le_inf_right (meet U s) h)).op).hom).comp (LinearMap.proj s)

def preTerm : TopCat.Presheaf (ModuleCat.{0} ℚ) X where
  obj V := ModuleCat.of ℚ (Row U A n V.unop)
  map i := ModuleCat.ofHom (res U A n i.unop.le)
  map_id := by
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact ConcreteCategory.congr_hom ((A.X (n-deg s)).obj.map_id _) (x s)
  map_comp := by
    intro V W Z f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact ConcreteCategory.congr_hom ((A.X (n-deg s)).obj.map_comp
      (homOfLE (inf_le_inf_right (meet U s) f.unop.le)).op
      (homOfLE (inf_le_inf_right (meet U s) g.unop.le)).op) (x s)

theorem preTerm_sheaf : (preTerm U A n).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι B x hx
  have glue (s : Cell σ) : ∃! a : Sec A (n-deg s) (iSup B ⊓ meet U s),
      ∀ i, (A.X (n-deg s)).obj.map
        (homOfLE (inf_le_inf_right (meet U s) (le_iSup B i))).op a = x i s := by
    refine TopCat.Sheaf.existsUnique_gluing' (A.X (n-deg s))
      (fun i => B i ⊓ meet U s) _ (fun i => homOfLE (inf_le_inf_right _ (le_iSup B i)))
      ?_ (fun i => x i s) ?_
    · rw [iSup_inf_eq]
    · intro i j
      let F := (A.X (n-deg s)).obj
      let h : (B i ⊓ meet U s) ⊓ (B j ⊓ meet U s) ≤ (B i ⊓ B j) ⊓ meet U s :=
        by exact le_inf (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right)
      have e := congrArg (F.map (homOfLE h).op) (congrFun (hx i j) s)
      change F.map _ (F.map _ _) = F.map _ (F.map _ _) at e
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← ConcreteCategory.comp_apply,
        ← F.map_comp] at e
      exact e
  exact ⟨fun s => (glue s).choose, fun i => funext fun s => (glue s).choose_spec.1 i,
    fun a ha => funext fun s => (glue s).choose_spec.2 (a s) (fun i => congrFun (ha i) s)⟩

/-- The sheaf of total degree `n` cochains. -/
def term : Sh X := ⟨preTerm U A n, preTerm_sheaf U A n⟩

/-- Read an entry on a smaller open in a prescribed degree. Zero extension
to the empty face makes the formula valid even on vertices. -/
def entry (s : Finset σ) (k : ℤ) (W : Opens X) :
    Row U A n V →ₗ[ℚ] Sec A k W := by
  classical
  exact if h : ∃ hs : s.Nonempty, W ≤ V ⊓ region U s ∧ n - deg ⟨s,hs⟩ = k then
    (eqToHom (show Sec A (n - deg ⟨s,h.choose⟩) W = Sec A k W from
      congrArg (fun l => Sec A l W) h.choose_spec.2)).hom.comp
        (((A.X (n - deg ⟨s,h.choose⟩)).obj.map (homOfLE h.choose_spec.1).op).hom.comp
          (LinearMap.proj (⟨s,h.choose⟩ : Cell σ)))
  else 0

theorem entry_eq (s : Cell σ) (W : Opens X) (h : W ≤ V ⊓ meet U s) (x : Row U A n V) :
    entry U A n V s.val (n - deg s) W x =
      (A.X (n - deg s)).obj.map (homOfLE h).op (x s) := by
  unfold entry
  rw [dif_pos ⟨s.prop,h,rfl⟩]
  rfl

theorem entry_self (s : Cell σ) (x : Row U A n V) :
    entry U A n V s.val (n - deg s) (V ⊓ meet U s) x = x s := by
  rw [entry_eq U A n V s _ le_rfl]
  exact ConcreteCategory.congr_hom ((A.X (n-deg s)).obj.map_id _) (x s)

variable [LinearOrder σ]

def horizontal : Row U A n V →ₗ[ℚ] Row U A (n+1) V :=
  LinearMap.pi fun s => ∑ i ∈ s.val, sign s.val i •
    entry U A n V (s.val.erase i) (n+1 - deg s) (V ⊓ meet U s)

def vertical : Row U A n V →ₗ[ℚ] Row U A (n+1) V :=
  LinearMap.pi fun s => ((-1 : ℤ) ^ deg s) •
    (((A.d (n - deg s) (n+1 - deg s)).hom.app (op (V ⊓ meet U s))).hom.comp
      (LinearMap.proj s))

def d : Row U A n V →ₗ[ℚ] Row U A (n+1) V :=
  horizontal U A n V + vertical U A n V

end
end BinomialPowerSums.KatzCech
