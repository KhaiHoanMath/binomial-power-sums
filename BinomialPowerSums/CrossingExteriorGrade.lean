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

private def fromCoefficients (b : Module.Basis (Fin d) S Ω[S⁄K]) (t : Fin d → A) (n w : ℕ) :
    ((s : Fin n ↪o Fin d) → I t s w) →ₗ[A] ⋀[S]^n Ω[S⁄K] :=
  ((formCoordinates b n).symm.restrictScalars A).toLinearMap.comp
    (LinearMap.pi fun s => (Algebra.linearMap A S).comp ((Submodule.subtype (I t s w : Submodule A A)).comp (LinearMap.proj s)))

private theorem fromCoefficients_apply (b : Module.Basis (Fin d) S Ω[S⁄K]) (t : Fin d → A) (n w : ℕ)
    (c : (s : Fin n ↪o Fin d) → I t s w) (s : Fin n ↪o Fin d) :
    formCoordinates b n (fromCoefficients b t n w c) s = algebraMap A S (c s) :=
  congrFun ((formCoordinates b n).apply_symm_apply _) s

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

private def termEquiv (b : Module.Basis (Fin d) S Ω[S⁄K]) (t : Fin d → A) (n w : ℕ)
    (P : Submodule A (⋀[S]^n Ω[S⁄K])) (hP : P = exteriorLattice b t n w) (hinj : Function.Injective (algebraMap A S)) :
    ((s : Fin n ↪o Fin d) → I t s w) ≃ₗ[A] P :=
  latticeEquiv (Algebra.linearMap A S) hinj ((formCoordinates b n).restrictScalars A)
    (fun s => (I t s w : Submodule A A)) P (fun x => by rw [hP]; rfl)

private theorem termEquiv_apply (b : Module.Basis (Fin d) S Ω[S⁄K]) (t : Fin d → A) (n w : ℕ)
    (P : Submodule A (⋀[S]^n Ω[S⁄K])) (hP : P = exteriorLattice b t n w) (hinj : Function.Injective (algebraMap A S))
    (c : (s : Fin n ↪o Fin d) → I t s w) (s : Fin n ↪o Fin d) :
    formCoordinates b n ((termEquiv b t n w P hP hinj c).1) s = algebraMap A S (c s) :=
  fromCoefficients_apply b t n w c s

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
  let U := weight (K:=K) (A:=A) u n (w+1)
  have hU : U=exteriorLattice b t n (w+1) := weight_eq_exteriorLattice b u t hl hr hB hreg n (w+1)
  let e := termEquiv b t n (w+1) U hU hinj
  let P := Submodule.comap (Submodule.subtype (weight (K:=K) (A:=A) u n (w+1))) (weight (K:=K) (A:=A) u n w)
  let Q (s : Fin n ↪o Fin d) := Submodule.comap (Submodule.subtype (I t s (w+1) : Submodule A A)) (I t s w)
  have he (c) : e c∈P ↔ ∀ s, c s∈Q s := by
    change (e c).1∈weight (A:=A) u n w ↔ _
    rw [weight_eq_exteriorLattice b u t hl hr hB hreg n w]
    constructor
    · intro h s
      obtain ⟨a,ha,he⟩ := h s
      have he' : algebraMap A S a = algebraMap A S (c s) := he.trans (termEquiv_apply b t n (w+1) U hU hinj c s)
      change (c s).1∈I t s w
      rwa [← hinj he']
    · intro h s
      exact ⟨(c s).1,h s,(termEquiv_apply b t n (w+1) U hU hinj c s).symm⟩
  exact (quotientProduct P Q e he).trans (LinearEquiv.piCongrRight fun s =>
    (coefficientResidueEquiv (fun i => t (s i)) Finset.univ w (ht s)).symm)

end
end BinomialPowerSums.CrossingResidue
