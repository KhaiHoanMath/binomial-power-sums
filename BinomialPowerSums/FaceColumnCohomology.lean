import BinomialPowerSums.FaceCohomologyConnection
import BinomialPowerSums.AffineGeometricReduction

/-! # Cohomology of the columns of the closed-face complex

In each Čech degree the exterior derivative acts separately on the de Rham
complexes of the intersections. Evaluation on the intersections identifies
column cohomology with the product of their cohomologies, compatibly with
the parameter connection. This applies also to the ambient column and to
empty intersections.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham FaceStratumDeRham PeriodSubquotient HarmonicPeriods
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

section ProductComplex
variable {ι : Type*} {X Y Z : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)]

private def prodMap (d : ∀ i, X i →ₗ[K] Y i) : ((i : ι) → X i) →ₗ[K] (i : ι) → Y i :=
  LinearMap.pi fun i => (d i).comp (LinearMap.proj i)

private def prodCycles (d : ∀ i, X i →ₗ[K] Y i) :
    LinearMap.ker (prodMap d) ≃ₗ[K] ((i : ι) → LinearMap.ker (d i)) where
  toFun a i := ⟨a.1 i, congrFun a.2 i⟩
  invFun a := ⟨fun i => (a i).1, funext fun i => (a i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prodCohomMap (d : ∀ i, X i →ₗ[K] Y i) (δ : ∀ i, Y i →ₗ[K] Z i) :
    LinearCohom (prodMap d) (prodMap δ) →ₗ[K] ((i : ι) → LinearCohom (d i) (δ i)) :=
  LinearMap.pi fun i : ι =>
    (boundariesInCycles (prodMap d) (prodMap δ)).mapQ
      (boundariesInCycles (d i) (δ i)) ((LinearMap.proj i).comp (prodCycles δ).toLinearMap) <| by
        rintro a ⟨x,hx⟩
        exact ⟨x i, congrFun hx i⟩

private def prodCohomEquiv (d : ∀ i, X i →ₗ[K] Y i) (δ : ∀ i, Y i →ₗ[K] Z i) :
    LinearCohom (prodMap d) (prodMap δ) ≃ₗ[K] ((i : ι) → LinearCohom (d i) (δ i)) :=
  LinearEquiv.ofBijective (prodCohomMap d δ) <| by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      rintro x hx
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h (i : ι) : ∃ v, d i v = a.1 i := by
        exact (Submodule.Quotient.mk_eq_zero (boundariesInCycles (d i) (δ i))).mp
          (congrFun hx i : Submodule.Quotient.mk (prodCycles δ a i) = 0)
      choose v hv using h
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,funext hv⟩
    · intro y
      choose a ha using fun i => Submodule.Quotient.mk_surjective (boundariesInCycles (d i) (δ i)) (y i)
      exact ⟨Submodule.Quotient.mk ((prodCycles δ).symm a), funext ha⟩

end ProductComplex

/-- Degree-q closed forms in a column are precisely the families of
closed q-forms on the individual intersections. -/
def columnCyclesEquiv (p q : ℕ) :
    LinearMap.ker (vert B p q) ≃ₗ[K] ((s : Tuple c p) → LinearMap.ker (d B (faces s) q)) :=
  prodCycles fun s : Tuple c p => d B (faces s) q

/-- The cohomology in exterior degree q+1 is the product of the actual
cohomology of the individual affine strata in that degree. -/
def columnCohomEquiv (p q : ℕ) :
    LinearCohom (vert B p q) (vert B p (q+1)) ≃ₗ[K]
      ((s : Tuple c p) → LinearCohom (d B (faces s) q) (d B (faces s) (q+1))) :=
  prodCohomEquiv (fun s : Tuple c p => d B (faces s) q) (fun s => d B (faces s) (q+1))


variable [Differential K]

/-- Parameter connection on the de Rham cohomology of an individual
open face intersection in degree q+1. -/
def stratumHConnection (E : Set (Fin c × Bool)) (q : ℕ) :
    Connection K (LinearCohom (d B E q) (d B E (q+1))) :=
  cohomologyConnection _ _ _ _ _ (d_horizontal B E q) (d_horizontal B E (q+1))

/-- Parameter connection on column cohomology in degree q+1. -/
def columnHConnection (p q : ℕ) :
    Connection K (LinearCohom (vert B p q) (vert B p (q+1))) :=
  cohomologyConnection _ _ _ _ _ (vert_horizontal B p q) (vert_horizontal B p (q+1))

/-- The degree-zero connection on one intersection, on closed regular functions. -/
def stratumZeroConnection (E : Set (Fin c × Bool)) :
    Connection K (LinearMap.ker (d B E 0)) :=
  (connection B E 0).restrict _ (d_horizontal B E 0).ker_stable

/-- Degree-zero connection for the entire column. -/
def columnZeroConnection (p : ℕ) : Connection K (LinearMap.ker (vert B p 0)) :=
  (cochainConnection B p 0).restrict _ (vert_horizontal B p 0).ker_stable

theorem columnCohomEquiv_horizontal (p q : ℕ) :
    (columnHConnection B p q).Horizontal
      (componentConnection fun s : Tuple c p => stratumHConnection B (faces s) q)
      (columnCohomEquiv B p q).toLinearMap := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem columnCyclesEquiv_horizontal (p : ℕ) :
    (columnZeroConnection B p).Horizontal
      (componentConnection fun s : Tuple c p => stratumZeroConnection B (faces s))
      (columnCyclesEquiv B p 0).toLinearMap := fun _ => rfl

private theorem property_of_components {ι : Type} [Finite ι]
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {W : Type u} [AddCommGroup W] [Module K W] (C : Connection K W)
    (D : ∀ i, Connection K (V i)) (e : W ≃ₗ[K] ((i : ι) → V i))
    (he : C.Horizontal (componentConnection D) e.toLinearMap)
    {P : DifferentialProperty.{u,u} K} (hP : SerreClosed P) (hD : ∀ i, P (D i)) : P C := by
  classical
  let : Fintype (ULift.{u} ι) := Fintype.ofFinite _
  let E := componentConnection fun i : ULift.{u} ι => D i.down
  have hE : P E := hP.finite_components _ (fun i => hD i.down)
  let eval : ((i : ULift.{u} ι) → V i.down) →ₗ[K] ((i : ι) → V i) :=
    LinearMap.pi fun i => LinearMap.proj (ULift.up i)
  apply hP.of_horizontal_surjective E C (e.symm.toLinearMap.comp eval) _ _ hE
  · intro a
    apply e.injective
    change e (e.symm (eval (E.deriv a))) = e (C.deriv (e.symm (eval a)))
    rw [e.apply_symm_apply]
    have hh : e (C.deriv (e.symm (eval a))) = (componentConnection D).deriv (e (e.symm (eval a))) :=
      he (e.symm (eval a))
    rw [hh,e.apply_symm_apply]
    rfl
  · intro x
    exact ⟨fun i => e x i.down, e.symm_apply_apply x⟩

/-- A Serre class containing each open-face cohomology in degree q+1
contains the corresponding column cohomology. -/
theorem columnH_mem (p q : ℕ) {P : DifferentialProperty.{u,u} K} (hP : SerreClosed P)
    (h : ∀ s : Tuple c p, P (stratumHConnection B (faces s) q)) : P (columnHConnection B p q) :=
  property_of_components _ _ (columnCohomEquiv B p q) (columnCohomEquiv_horizontal B p q) hP h

/-- The degree-zero case of descent of a Serre property from individual strata. -/
theorem columnZero_mem (p : ℕ) {P : DifferentialProperty.{u,u} K} (hP : SerreClosed P)
    (h : ∀ s : Tuple c p, P (stratumZeroConnection B (faces s))) : P (columnZeroConnection B p) :=
  property_of_components _ _ (columnCyclesEquiv B p 0) (columnCyclesEquiv_horizontal B p) hP h

omit [Differential K] in
/-- Every open face with nonzero coordinate ring is indexed by a compatible
choice of endpoints, and its restricted polar denominator is nonzero. -/
theorem exists_nonempty_selected (E : Set (Fin c × Bool)) [Nontrivial (FaceRing B E)] :
    ∃ s : Fin c → Option Bool, selectedFaces s = E ∧ restrictPolynomial s B ≠ 0 := by
  classical
  have hdis (j : Fin c) (hf : (j,false) ∈ E) (ht : (j,true) ∈ E) : False := by
    have := FaceStratumExtension.subsingleton_face_conflict B hf ht
    exact zero_ne_one (Subsingleton.elim (0 : FaceRing B E) 1)
  let s (j : Fin c) := if (j,true) ∈ E then some true else if (j,false) ∈ E then some false else none
  have hs : selectedFaces s = E := by
    ext ⟨j,b⟩
    change s j = some b ↔ _
    cases b <;> by_cases ht : (j,true) ∈ E <;> by_cases hf : (j,false) ∈ E <;>
      simp [s,ht,hf]
    exact hdis j hf ht
  refine ⟨s,hs,?_⟩
  have : Nontrivial (FaceRing B (selectedFaces s)) := hs.symm ▸ ‹Nontrivial (FaceRing B E)›
  have : Nontrivial (Localization.Away (restrictPolynomial s (polarPolynomial B))) :=
    (openFaceEquiv B s).toEquiv.symm.nontrivial
  intro hz
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (restrictPolynomial s (polarPolynomial B))) (restrictPolynomial s (polarPolynomial B))
  have hp : restrictPolynomial s (polarPolynomial B) = 0 := by simp [polarPolynomial,hz]
  let L := Localization.Away (restrictPolynomial s (polarPolynomial B))
  have he : algebraMap _ L (restrictPolynomial s (polarPolynomial B)) = 0 :=
    (congrArg (algebraMap _ L) hp).trans (map_zero _)
  exact not_isUnit_zero (he ▸ hu)

/-- Only the compatible, nonempty open strata enter the positive-degree
column criterion. The zero ring contributes zero cohomology. -/
theorem columnH_mem_of_nonempty (p q : ℕ) {P : DifferentialProperty.{u,u} K} (hP : SerreClosed P)
    (h : ∀ v : Fin c → Option Bool, restrictPolynomial v B ≠ 0 →
      P (stratumHConnection B (selectedFaces v) q)) : P (columnHConnection B p q) := by
  apply columnH_mem B p q hP
  intro s
  cases subsingleton_or_nontrivial (FaceRing B (faces s)) with
  | inl hz => exact hP.zero _ inferInstance
  | inr hn =>
    obtain ⟨v,hv,hB⟩ := exists_nonempty_selected B (faces s)
    rw [← hv]
    exact h v hB

theorem columnZero_mem_of_nonempty (p : ℕ) {P : DifferentialProperty.{u,u} K} (hP : SerreClosed P)
    (h : ∀ v : Fin c → Option Bool, restrictPolynomial v B ≠ 0 →
      P (stratumZeroConnection B (selectedFaces v))) : P (columnZeroConnection B p) := by
  apply columnZero_mem B p hP
  intro s
  cases subsingleton_or_nontrivial (FaceRing B (faces s)) with
  | inl hz => exact hP.zero _ inferInstance
  | inr hn =>
    obtain ⟨v,hv,hB⟩ := exists_nonempty_selected B (faces s)
    rw [← hv]
    exact h v hB

end
end BinomialPowerSums.FaceStratumCech
