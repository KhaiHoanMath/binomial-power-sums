import BinomialPowerSums.CrossingExteriorWeights

/-! # Residue coordinates of the intrinsic crossing weight quotients

Every exterior basis wedge has its own coefficient ideal. Passing
from the ideals to their quotients gives the individual coordinate
rings of the intersections, with a distinct coordinate for each
normal choice in each exterior basis wedge. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical

section Quotients
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]

private def quotientProduct (P : Submodule R V) (Q : ∀ i, Submodule R (U i))
    (e : ((i : ι) → U i) ≃ₗ[R] V) (he : ∀ a, e a ∈ P ↔ ∀ i, a i∈Q i) :
    (V ⧸ P) ≃ₗ[R] ((i : ι) → U i ⧸ Q i) := by
  let f := P.mkQ.comp e.toLinearMap
  let g := LinearMap.pi fun i => (Q i).mkQ.comp (LinearMap.proj i)
  have hf : Function.Surjective f := P.mkQ_surjective.comp e.surjective
  have hg : Function.Surjective g := by
    intro a
    choose c hc using fun i => (Q i).mkQ_surjective (a i)
    exact ⟨c,funext hc⟩
  have hk : f.ker = g.ker := by
    ext c
    change Submodule.Quotient.mk (e c) = (0:V ⧸ P) ↔ g c = 0
    rw [Submodule.Quotient.mk_eq_zero,he]
    constructor
    · intro h
      exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr (h i)
    · intro h i
      exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun h i)
  exact (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg))
private theorem quotientProduct_mk (P : Submodule R V) (Q : ∀ i, Submodule R (U i))
    (e : ((i : ι) → U i) ≃ₗ[R] V) (he : ∀ a, e a ∈ P ↔ ∀ i, a i∈Q i) (c : ∀i,U i) :
    quotientProduct P Q e he (Submodule.Quotient.mk (e c)) = fun i => Submodule.Quotient.mk (c i) := by
  change quotientProduct P Q e he ((P.mkQ.comp e.toLinearMap) c) = _
  simp only [quotientProduct,LinearEquiv.trans_apply,LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk]
  rfl

/-- The quotient of a submodule by its intersection with a lower submodule. -/
def moduleGrade (P Q : Submodule R V) := P ⧸ Submodule.comap P.subtype Q

instance (P Q : Submodule R V) : AddCommGroup (moduleGrade P Q) :=
  inferInstanceAs (AddCommGroup (P ⧸ Submodule.comap P.subtype Q))

instance (P Q : Submodule R V) : Module R (moduleGrade P Q) :=
  inferInstanceAs (Module R (P ⧸ Submodule.comap P.subtype Q))
end Quotients

variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
private abbrev I (t : Fin d → A) {n : ℕ} (s : Fin n ↪o Fin d) (w : ℕ) :=
  coefficientIdeal (fun j => t (s j)) Finset.univ w

private def latticeEquiv {R L M ι : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (g : R →ₗ[R] L) (hg : Function.Injective g)
    (e : M ≃ₗ[R] (ι → L)) (I : ι → Submodule R R) (P : Submodule R M)
    (hp : ∀ x, x∈P ↔ ∀ j, ∃ a∈I j, g a=e x j) : ((j:ι) → I j) ≃ₗ[R] P := by
  let g' : ((j:ι) → I j) →ₗ[R] (ι→L) := LinearMap.pi fun j => g.comp ((I j).subtype.comp (LinearMap.proj j))
  let f := e.symm.toLinearMap.comp g'
  have hf (c : (j:ι) → I j) (j:ι) : e (f c) j=g (c j) := congrFun (e.apply_symm_apply (g' c)) j
  apply LinearEquiv.ofBijective (f.codRestrict P fun c => (hp _).2 fun j => ⟨(c j).1,(c j).2,(hf c j).symm⟩)
  constructor
  · intro c a h
    funext j
    apply Subtype.ext
    exact hg ((hf c j).symm.trans ((congrArg (fun x : P => e x.1 j) h).trans (hf a j)))
  · intro x
    choose a ha he using (hp x.1).mp x.2
    let c (j:ι) : I j := ⟨a j,ha j⟩
    refine ⟨c,Subtype.ext (e.injective (funext fun j => (hf c j).trans (he j)))⟩

private def latticeGrades {R L M ι : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (g : R →ₗ[R] L) (hg : Function.Injective g)
    (e : M ≃ₗ[R] (ι → L)) (I₁ I₀ : ι → Submodule R R) (P₁ P₀ : Submodule R M)
    (h₁ : ∀ x, x∈P₁ ↔ ∀ j, ∃ a∈I₁ j, g a=e x j)
    (h₀ : ∀ x, x∈P₀ ↔ ∀ j, ∃ a∈I₀ j, g a=e x j) :
    moduleGrade P₁ P₀ ≃ₗ[R] ((j:ι) → moduleGrade (I₁ j) (I₀ j)) := by
  let E := latticeEquiv g hg e I₁ P₁ h₁
  let Q (j:ι) := (I₀ j).comap (I₁ j).subtype
  have coeff (c : ∀ j,I₁ j) (j:ι) : e (E c).1 j=g (c j) :=
    congrFun (e.apply_symm_apply _) j
  have H (c : ∀j,I₁ j) : E c ∈ P₀.comap P₁.subtype ↔ ∀ j,c j∈Q j := by
    change (E c).1∈P₀ ↔ _
    rw [h₀]
    constructor
    · intro h j
      obtain ⟨a,ha,he⟩ := h j
      change (c j).1∈I₀ j
      rwa [← hg (he.trans (coeff c j))]
    · exact fun h j => ⟨(c j).1,h j,(coeff c j).symm⟩
  exact quotientProduct (P₀.comap P₁.subtype) Q E H

private theorem latticeGrades_mk {R L M ι : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] (g : R →ₗ[R] L) (hg : Function.Injective g)
    (e : M ≃ₗ[R] (ι → L)) (I₁ I₀ : ι → Submodule R R) (P₁ P₀ : Submodule R M)
    (h₁ : ∀ x, x∈P₁ ↔ ∀ j, ∃ a∈I₁ j, g a=e x j)
    (h₀ : ∀ x, x∈P₀ ↔ ∀ j, ∃ a∈I₀ j, g a=e x j)
    (x : P₁) (c : ∀ j,I₁ j) (hc : ∀j,e x.1 j=g (c j)) :
    latticeGrades g hg e I₁ I₀ P₁ P₀ h₁ h₀ (Submodule.Quotient.mk x) =
      fun j => Submodule.Quotient.mk (p:=(I₀ j).comap (I₁ j).subtype) (c j) := by
  let E := latticeEquiv g hg e I₁ P₁ h₁
  have h : x=E c := by
    apply Subtype.ext
    apply e.injective
    funext j
    have he : e (E c).1 j=g (c j) := congrFun (e.apply_symm_apply _) j
    exact (hc j).trans he.symm
  rw [h]
  unfold latticeGrades
  apply quotientProduct_mk

/-- The intrinsic positive weight quotient, as an A-module of forms on the chart. -/
abbrev ExteriorGrade (A : Type*) [CommRing A] [Algebra K A] [Algebra A S] [IsScalarTower K A S]
    (u : J → Sˣ) (n w : ℕ) :=
  moduleGrade (weight (K:=K) (A:=A) u n (w+1)) (weight (K:=K) (A:=A) u n w)

set_option maxHeartbeats 900000 in
/-- Each coordinate of the true Kähler grade is the coordinate ring
of the intersection specified by its surviving logarithmic factors.
The affine chart embeds in its open, and each omitted coordinate is a
nonzero divisor on the corresponding intersection. -/
def exteriorResidueEquiv (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : J → Sˣ) (t : Fin d → A)
    (hl : ∀ i x, x∈logOne (A:=A) u → ∃ a:A, algebraMap A S a=b.coord i x)
    (hr : ∀ i x, x∈regularOne (A:=A) → ∃ a:A, algebraMap A S (t i*a)=b.coord i x)
    (hB : ∀ i, b i∈logOne (A:=A) u) (hreg : ∀ i, algebraMap A S (t i) • b i∈regularOne (A:=A))
    (hinj : Function.Injective (algebraMap A S)) (n w : ℕ)
    (ht : ∀ s : Fin n ↪o Fin d, transverse (fun i => t (s i)) Finset.univ (w+1)) :
    ExteriorGrade (K:=K) A u n w ≃ₗ[A]
      ((s : Fin n ↪o Fin d) → (T : Stratum (Finset.univ : Finset (Fin n)) (w+1)) → A ⧸ faceIdeal (fun i => t (s i)) T.1) := by
  let P (v:ℕ) := weight (K:=K) (A:=A) u n v
  let E := (formCoordinates b n).restrictScalars A
  let g := Algebra.linearMap A S
  let I' (v:ℕ) (s : Fin n ↪o Fin d) : Submodule A A := I t s v
  have H (v:ℕ) (x : ⋀[S]^n Ω[S⁄K]) : x∈P v ↔ ∀ s, ∃ a∈I' v s,g a=E x s := by
    change x∈weight (K:=K) (A:=A) u n v ↔ _
    rw [weight_eq_exteriorLattice b u t hl hr hB hreg n v]
    rfl
  let L := latticeGrades g hinj E (I' (w+1)) (I' w) (P (w+1)) (P w) (H (w+1)) (H w)
  let G (s : Fin n ↪o Fin d) :
      moduleGrade (I' (w+1) s) (I' w s) ≃ₗ[A] ((T : Stratum (Finset.univ : Finset (Fin n)) (w+1)) →
          A ⧸ faceIdeal (fun i => t (s i)) T.1) :=
    (coefficientResidueEquiv (fun i => t (s i)) Finset.univ w (ht s)).symm
  exact L.trans (LinearEquiv.piCongrRight G)
set_option maxHeartbeats 900000 in
/-- Computing the residue on a lifted form amounts to reducing each
coefficient of its squarefree monomial expansion on the indicated face.
The lifts of the coefficients can be arbitrary. -/
theorem exteriorResidueEquiv_class (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : J → Sˣ) (t : Fin d → A)
    (hl : ∀ i x, x∈logOne (A:=A) u → ∃ a:A, algebraMap A S a=b.coord i x)
    (hr : ∀ i x, x∈regularOne (A:=A) → ∃ a:A, algebraMap A S (t i*a)=b.coord i x)
    (hB : ∀ i, b i∈logOne (A:=A) u) (hreg : ∀ i, algebraMap A S (t i) • b i∈regularOne (A:=A))
    (hinj : Function.Injective (algebraMap A S)) (n w : ℕ)
    (ht : ∀ s : Fin n ↪o Fin d, transverse (fun i => t (s i)) Finset.univ (w+1))
    (x : weight (K:=K) (A:=A) u n (w+1))
    (c : (s : Fin n ↪o Fin d) → Stratum (Finset.univ : Finset (Fin n)) (w+1) → A)
    (hc : ∀ s, formCoordinates b n x.1 s = algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (c s))) :
    exteriorResidueEquiv b u t hl hr hB hreg hinj n w ht (Submodule.Quotient.mk x) =
      fun s T => Ideal.Quotient.mk (faceIdeal (fun j => t (s j)) T.1) (c s T) := by
  let I' (v:ℕ) (s : Fin n ↪o Fin d) : Submodule A A := I t s v
  let a (s : Fin n ↪o Fin d) : I' (w+1) s :=
    ⟨insertSum (fun j => t (s j)) Finset.univ (w+1) (c s),insert_mem _ _ _ _⟩
  let P (v : ℕ) := weight (K:=K) (A:=A) u n v
  let E := (formCoordinates b n).restrictScalars A
  let g := Algebra.linearMap A S
  have hg : Function.Injective g := hinj
  have H (v:ℕ) (z : ⋀[S]^n Ω[S⁄K]) : z∈P v ↔ ∀ s, ∃ y∈I' v s,g y=E z s := by
    change z∈weight (K:=K) (A:=A) u n v ↔ _
    rw [weight_eq_exteriorLattice b u t hl hr hB hreg n v]
    rfl
  let L := latticeGrades g hg E (I' (w+1)) (I' w) (P (w+1)) (P w) (H (w+1)) (H w)
  have hL : L (Submodule.Quotient.mk x) = fun j => Submodule.Quotient.mk (p:=(I' w j).comap (I' (w+1) j).subtype) (a j) :=
    latticeGrades_mk g hg E (I' (w+1)) (I' w) (P (w+1)) (P w) (H (w+1)) (H w) x a hc
  funext s
  let F := coefficientResidueEquiv (fun j => t (s j)) Finset.univ w (ht s)
  change F.symm (L (Submodule.Quotient.mk x) s) = _
  apply F.injective
  exact (F.apply_symm_apply _).trans ((congrFun hL s).trans
    (coefficientResidueEquiv_mk (fun j => t (s j)) Finset.univ w (ht s) (c s)).symm)

/-- Every residue class has a representative whose coefficients have the
exact squarefree expansion. The construction chooses lifts only of the
finite array of face classes. -/
theorem exteriorGrade_representative (b : Module.Basis (Fin d) S Ω[S⁄K]) (u : J → Sˣ) (t : Fin d → A)
    (hl : ∀ i x, x∈logOne (A:=A) u → ∃ a:A, algebraMap A S a=b.coord i x)
    (hr : ∀ i x, x∈regularOne (A:=A) → ∃ a:A, algebraMap A S (t i*a)=b.coord i x)
    (hB : ∀ i, b i∈logOne (A:=A) u) (hreg : ∀ i, algebraMap A S (t i) • b i∈regularOne (A:=A))
    (hinj : Function.Injective (algebraMap A S)) (n w : ℕ)
    (ht : ∀ s : Fin n ↪o Fin d, transverse (fun i => t (s i)) Finset.univ (w+1))
    (α : ExteriorGrade (K:=K) A u n w) :
    ∃ (x : weight (K:=K) (A:=A) u n (w+1))
      (c : (s : Fin n ↪o Fin d) → Stratum (Finset.univ : Finset (Fin n)) (w+1) → A),
      α=Submodule.Quotient.mk x ∧ ∀ s,formCoordinates b n x.1 s =
        algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (c s)) := by
  let F := exteriorResidueEquiv b u t hl hr hB hreg hinj n w ht
  choose c hc using fun (s : Fin n ↪o Fin d) (T : Stratum (Finset.univ : Finset (Fin n)) (w+1)) =>
    Ideal.Quotient.mk_surjective (I:=faceIdeal (fun j => t (s j)) T.1) (F α s T)
  let a (s : Fin n ↪o Fin d) := insertSum (fun j => t (s j)) Finset.univ (w+1) (c s)
  let x := (formCoordinates b n).symm (fun s => algebraMap A S (a s))
  have he (s : Fin n ↪o Fin d) : formCoordinates b n x s=algebraMap A S (a s) :=
    congrFun ((formCoordinates b n).apply_symm_apply _) s
  have hx : x∈weight (A:=A) u n (w+1) := by
    rw [weight_eq_exteriorLattice b u t hl hr hB hreg n (w+1)]
    exact fun s => ⟨a s,insert_mem _ _ _ _,(he s).symm⟩
  refine ⟨⟨x,hx⟩,c,F.injective ?_,he⟩
  exact (funext fun s => funext fun T => (hc s T).symm).trans
    (exteriorResidueEquiv_class b u t hl hr hB hreg hinj n w ht ⟨x,hx⟩ c he).symm

end
end BinomialPowerSums.CrossingResidue
