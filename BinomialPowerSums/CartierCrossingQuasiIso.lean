import BinomialPowerSums.CartierCrossingComparison
import BinomialPowerSums.UniversalExteriorComparison
import BinomialPowerSums.ModuleCatQuasiIsoCriteria
import Mathlib.Algebra.Homology.QuasiIso

/-! # The logarithmic inclusion on a smooth affine SNC chart

The ambient differential is the universal de Rham differential of the ring
map. Restricting it to the logarithmic lattices gives a literal subcomplex.
On a principal complement of a finite SNC coordinate family its inclusion
is a quasi-isomorphism, including when the family is empty. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open CategoryTheory KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {K A S J : Type u} [Field K] [CommRing A] [CommRing S]
  [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S] {d : ℕ}

/-- The ordinary affine complex of actual exterior Kähler forms. -/
def punctureComplex (K S : Type u) [Field K] [CommRing S] [Algebra K S] :
    CochainComplex (ModuleCat.{u} K) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of K (⋀[S]^q Ω[S⁄K]))
    (fun q => ModuleCat.ofHom (deRhamDifferential (A:=K) (B:=S) q))
    fun q => ModuleCat.hom_ext (deRhamDifferential_comp_deRhamDifferential q)

theorem punctureComplex_d (q : ℕ) : (punctureComplex K S).d q (q+1) =
    ModuleCat.ofHom (deRhamDifferential (A:=K) (B:=S) q) := by
  simp only [punctureComplex,CochainComplex.of_d]

section Lattice
variable (v : J → Sˣ) (w : ℕ)
variable (hd : ∀ q (a : ⋀[S]^q Ω[S⁄K]), a ∈ weight (A:=A) v q w →
  deRhamDifferential (A:=K) q a ∈ weight (A:=A) v (q+1) w)

private def latticeD (q : ℕ) : weightSpace (K:=K) (A:=A) v q w →ₗ[K]
    weightSpace (K:=K) (A:=A) v (q+1) w :=
  ((deRhamDifferential (A:=K) (B:=S) q).comp (weightSpace (A:=A) v q w).subtype).codRestrict _
    (fun a => hd q a.1 a.2)

/-- The subcomplex with universal differential and actual logarithmic terms. -/
def latticeComplex : CochainComplex (ModuleCat.{u} K) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of K (weightSpace (K:=K) (A:=A) v q w))
    (fun q => ModuleCat.ofHom (latticeD v w hd q)) fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact Subtype.ext (deRhamDifferential_comp_self q a.1)

private theorem latticeComplex_d (q : ℕ) : (latticeComplex v w hd).d q (q+1) =
    ModuleCat.ofHom (latticeD v w hd q) := by
  simp only [latticeComplex,CochainComplex.of_d]

/-- Inclusion into the ordinary complex is the inclusion of submodules in
each degree. -/
def latticeInclusion : latticeComplex v w hd ⟶ punctureComplex K S :=
  CochainComplex.ofHom (fun q => ModuleCat.ofHom (weightSpace (K:=K) (A:=A) v q w).subtype) fun q => by
    rw [punctureComplex_d, latticeComplex_d]
    rfl

private theorem quasiIso_of_descent
    (hzero : ∀ x, deRhamDifferential (A:=K) (B:=S) 0 x = 0 → x ∈ weight (A:=A) v 0 w)
    (hrep : ∀ n x, deRhamDifferential (A:=K) (B:=S) (n+1) x = 0 →
      ∃ y ∈ weight (A:=A) v (n+1) w, deRhamDifferential (A:=K) (n+1) y = 0 ∧
        ∃ z, deRhamDifferential (A:=K) n z = x-y)
    (hprim : ∀ n z, deRhamDifferential (A:=K) (B:=S) n z ∈ weight (A:=A) v (n+1) w →
      ∃ y ∈ weight (A:=A) v n w, deRhamDifferential (A:=K) n y = deRhamDifferential (A:=K) n z) :
    QuasiIso (latticeInclusion v w hd) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    apply moduleCat_quasiIso_of_cycles
    · intro a _ b hb
      change (punctureComplex K S).d 0 0 b = a.1 at hb
      rw [(punctureComplex K S).shape 0 0 (by decide)] at hb
      have ha : a = 0 := Subtype.ext hb.symm
      exact ⟨0, by simp [ha]⟩
    · intro z hz
      change (punctureComplex K S).d 0 1 z = 0 at hz
      rw [punctureComplex_d] at hz
      refine ⟨⟨z,hzero z hz⟩,?_,0,?_⟩
      · change (latticeComplex v w hd).d 0 1 _ = 0
        rw [latticeComplex_d]
        exact Subtype.ext hz
      · rw [map_zero,zero_add]
        rfl
  | succ n =>
    rw [quasiIsoAt_iff' _ n (n+1) ((n+1)+1) (by simp) (by simp)]
    apply moduleCat_quasiIso_of_cycles
    · intro a _ z hz
      change (punctureComplex K S).d n (n+1) z = a.1 at hz
      rw [punctureComplex_d] at hz
      change deRhamDifferential (A:=K) n z = a.1 at hz
      obtain ⟨y,hy,he⟩ := hprim n z (hz.symm ▸ a.2)
      refine ⟨⟨y,hy⟩,?_⟩
      change (latticeComplex v w hd).d n (n+1) _ = _
      rw [latticeComplex_d]
      exact Subtype.ext (he.trans hz)
    · intro z hz
      change (punctureComplex K S).d (n+1) ((n+1)+1) z = 0 at hz
      rw [punctureComplex_d] at hz
      obtain ⟨y,hy,he,b,hb⟩ := hrep n z hz
      refine ⟨⟨y,hy⟩,?_,b,?_⟩
      · change (latticeComplex v w hd).d (n+1) ((n+1)+1) _ = 0
        rw [latticeComplex_d]
        exact Subtype.ext he
      · change (punctureComplex K S).d n (n+1) b + (show (punctureComplex K S).X (n+1) from y) = z
        rw [punctureComplex_d]
        exact (congrArg (· + y) hb).trans (sub_add_cancel z y)


/-- Equality of the lattices in each degree identifies the inclusion chain maps.
The two lists of logarithmic generators may have unrelated index types. -/
theorem latticeInclusion_congr {I : Type u} (v' : I → Sˣ) (w' : ℕ)
    (hd' : ∀ q (a : ⋀[S]^q Ω[S⁄K]), a ∈ weight (A:=A) v' q w' →
      deRhamDifferential (A:=K) q a ∈ weight (A:=A) v' (q+1) w')
    (he : ∀ q, weight (K:=K) (A:=A) v q w = weight v' q w') :
    QuasiIso (latticeInclusion v w hd) ↔ QuasiIso (latticeInclusion v' w' hd') := by
  let e (q : ℕ) : ModuleCat.of K (weightSpace (K:=K) (A:=A) v q w) ≅
      ModuleCat.of K (weightSpace (K:=K) (A:=A) v' q w') := (LinearEquiv.ofEq (weightSpace (K:=K) (A:=A) v q w)
    (weightSpace (A:=A) v' q w') (congrArg (Submodule.restrictScalars K) (he q))).toModuleIso
  let H : latticeComplex v w hd ≅ latticeComplex v' w' hd' :=
    HomologicalComplex.Hom.isoOfComponents e (by
      rintro q j rfl
      rw [latticeComplex_d,latticeComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext (fun _ => Subtype.ext rfl)))
  apply quasiIso_iff_of_arrow_mk_iso
  refine Arrow.isoMk H (Iso.refl _) ?_
  apply HomologicalComplex.hom_ext
  intro q
  exact ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))

end Lattice

section Chart
variable [CharZero K]
variable (normal : J ↪ Fin d) (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A)
variable (hdt : ∀ i, b (normal i) = D K A (r i))
variable (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
variable (ids : List J) (hn : ids.Nodup) (all : ∀ i, i∈ids)
variable [IsLocalization.Away (ids.map r).prod S]
local notation "p" => List.prod (List.map r ids)
local notation "v" => componentUnit (S:=S) r ids all
local notation "c" => logBasis p normal b v

omit [CharZero K] in
include hdt hc in
theorem universal_weight_stable (q w : ℕ) (x : ⋀[S]^q Ω[S⁄K]) (hx : x ∈ weight (A:=A) v q w) :
    deRhamDifferential (A:=K) q x ∈ weight (A:=A) v (q+1) w := by
  have hr i := (componentUnit_val (S:=S) r ids all i).symm
  have hc' := logBasis_closed p normal b r v hr hdt hc
  rw [← UniversalExterior.frameExteriorD_eq_universal c hc']
  exact exteriorD_weight c hc' v q w hx

include hdt hc hn in
/-- The canonical inclusion on an affine SNC chart is a quasi-isomorphism in
the category of cochain complexes of vector spaces over the base field. -/
theorem canonical_quasiIso :
    QuasiIso (latticeInclusion v d (fun q => universal_weight_stable normal b r hdt hc ids all q d)) := by
  have hr i := (componentUnit_val (S:=S) r ids all i).symm
  have hc' := logBasis_closed p normal b r v hr hdt hc
  have hd := UniversalExterior.frameExteriorD_eq_universal c hc'
  have hp := canonical_product (S:=S) r ids all
  let V := fun j => frameDerivative c (normal j)
  have hdia (j : J) : V j (v j : S) = v j := by
    exact (normal_equation p normal b r v hr hdt j j).trans (if_pos rfl)
  have hoff (i j : J) (he : i≠j) : V i (v j : S) = 0 := by
    simpa only [if_neg he] using normal_equation p normal b r v hr hdt i j
  have hcomm (i : J) (a : Fin d) := hc' (normal i) a
  have hA (i : J) (a : A) : ∃ z : A, V i (algebraMap A S a) = (v i:S) * algebraMap A S z :=
    ⟨_, normal_field p normal b r v hr i a⟩
  have htan := normal_tangent p normal b r v hr hdt
  have hW := weight_iff_regular p normal b r v hr hdt
  apply quasiIso_of_descent
  · intro x hx
    rw [← hd] at hx
    apply logarithmic_function p normal b r v hr hdt hc ids hn hp
    rw [hx]
    exact Submodule.zero_mem _
  · intro n x hx
    simp only [← hd] at hx ⊢
    exact PoleOrder.affine_crossing_representative p c hc' v V ids hn hp hdia hoff hcomm hA n d (hW _) x hx
  · intro n z hz
    simp only [← hd] at hz ⊢
    cases n with
    | zero =>
      exact ⟨z,logarithmic_function p normal b r v hr hdt hc ids hn hp z hz,rfl⟩
    | succ n =>
      exact PoleOrder.affine_crossing_primitive v r hr p c hc' V ids hn hp hdia hoff hcomm hA htan d hW n z hz

end Chart
end
end BinomialPowerSums.CartierCrossing
