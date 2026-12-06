import BoundaryStrata
import Hironaka.Scheme.Snc.TotalTransformOnCentre
import Mathlib.RingTheory.Etale.Kaehler

/-! # Étale Kähler coframes on smooth simple normal crossing charts

Every point on the resolved scheme lies in a smooth affine coordinate chart.
On that chart the boundary components which meet it are cut out by distinct
members of an exact Kähler coframe. We first take an affine open of constant
relative dimension, and then the affine SNC chart in that open. The composite
open immersion is therefore affine as a scheme. -/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData Ideal KaehlerDifferential
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k]

/-- The differential of each étale polynomial coordinate is a member of a
basis of the actual relative Kähler module. -/
theorem exists_exactCoframe_of_etale_aeval {A : Type} [CommRing A] [Algebra k A]
    {n : ℕ} (v : Fin n → A) (h : (MvPolynomial.aeval (R:=k) v).toRingHom.Etale) :
    ∃ b : Module.Basis (Fin n) A Ω[A⁄k], ∀ i, b i = D k A (v i) := by
  let := (MvPolynomial.aeval (R:=k) v).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap k A a = (MvPolynomial.aeval v) (algebraMap k (MvPolynomial (Fin n) k) a)
      rw [MvPolynomial.algebraMap_eq,MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := h
  let P := MvPolynomial (Fin n) k
  let e := tensorKaehlerEquivOfFormallyEtale k P A
  refine ⟨((mvPolynomialBasis k (Fin n)).baseChange A).map e,?_⟩
  intro i
  rw [Module.Basis.map_apply,Module.Basis.baseChange_apply,mvPolynomialBasis_apply]
  change tensorKaehlerEquivOfFormallyEtale k P A _ = _
  rw [tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,one_smul,map_D]
  exact congrArg (D k A) (MvPolynomial.aeval_X v i)

variable {X : Scheme} {ι : Type}

/-- The affine SNC chart at a point, with its actual component equations.
The closed point of the chart indexes the active boundary components. -/
structure SncChartAt (f : X ⟶ Spec (.of k)) (D : ι → X.IdealSheafData) (x : X) where
  ambient : X.affineOpens
  mem_ambient : x ∈ ambient.1
  center : (ambient.1 : Scheme)
  U : (ambient.1 : Scheme).affineOpens
  mem : (⟨x,mem_ambient⟩ : (ambient.1 : Scheme)) ∈ U.1
  center_mem : center ∈ U.1
  dim : ℕ
  coords : Fin dim → Γ((ambient.1 : Scheme), U.1)
  etale : Etale (toAffineSpace (ambient.1.ι ≫ f) U.1 coords)
  normal : {i : ι // center ∈ ((D i).comap ambient.1.ι).support} ↪ Fin dim
  equations : ∀ i, ((D i.1).comap ambient.1.ι).ideal U = Ideal.span {coords (normal i)}
  absent : ∀ i, center ∉ ((D i).comap ambient.1.ι).support →
    ((D i).comap ambient.1.ι).comap U.1.ι = ⊤

namespace SncChartAt
variable {f : X ⟶ Spec (.of k)} {D : ι → X.IdealSheafData} {x : X} (C : SncChartAt f D x)

/-- The chart algebra is formed with its section algebra over the parameter field. -/
abbrev algebra := (C.ambient.1.ι ≫ f).sectionsAlgebra C.U.1

/-- The ordinary cotangent coframe starts with the chosen coordinate
differentials, independently of the global geometry of the chart. -/
theorem exactCoframe :
    letI := C.algebra
    ∃ b : Module.Basis (Fin C.dim) Γ((C.ambient.1 : Scheme), C.U.1)
        Ω[Γ((C.ambient.1 : Scheme), C.U.1)⁄k],
      ∀ i, b i = KaehlerDifferential.D k _ (C.coords i) := by
  let := C.algebra
  exact exists_exactCoframe_of_etale_aeval C.coords
    ((etale_toAffineSpace_iff (C.ambient.1.ι ≫ f) C.U.2 C.coords).mp C.etale)

end SncChartAt

variable [CharZero k]

/-- An arbitrary point of a smooth SNC pair admits an adapted affine chart.
The auxiliary closed specialization lies on the same chart as the given point. -/
theorem exists_sncChartAt (f : X ⟶ Spec (.of k)) [Smooth f]
    (E : Scheme.DivisorFamily X) (hE : E.IsSnc) (x : X) : Nonempty (SncChartAt f E.component x) := by
  classical
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x₀,hs,hx₀⟩ := exists_closedPoint_specializes x
  obtain ⟨n,z,hz,c,hci,hc⟩ := hE.2 x₀
  obtain ⟨V,hV,m,hm⟩ := exists_affineOpen_smoothOfRelativeDimension f x₀
  let y₀ : (V.1 : Scheme) := ⟨x₀,hV⟩
  have hy₀ : IsClosed ({y₀} : Set (V.1 : Scheme)) := by
    have e : ({y₀} : Set (V.1 : Scheme)) = V.1.ι ⁻¹' {x₀} := by
      ext w
      constructor
      · rintro rfl; rfl
      · exact fun hw => Subtype.ext hw
    rw [e]
    exact hx₀.preimage V.1.ι.continuous
  let s : Finset (Fin n) := ∅
  have hZ : (⊥ : X.IdealSheafData).stalkIdeal x₀ = span (z '' ↑s) := by
    rw [Scheme.IdealSheafData.stalkIdeal_bot]
    simp [s]
  obtain ⟨w,hw,hZw,c',hc'i,hc'⟩ := snc_data_comap_ι E.component ⊥ V.1 y₀ hz hZ c hci hc
  have hnm : n=m := by
    have hd := Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed (V.1.ι ≫ f) m hy₀
    have he := hw.2
    rw [hd] at he
    exact_mod_cast he
  subst hnm
  obtain ⟨T,e,hei,_,hD,hno⟩ := exists_etaleCoordinatesAdapted_of_snc (V.1.ι ≫ f) n
    (fun i => (E.component i).comap V.1.ι) hy₀ hw.1.symm s hZw c' hc'i hc'
  have hxV := hs.mem_open V.1.isOpen hV
  have hspecial : (⟨x,hxV⟩ : (V.1 : Scheme)) ⤳ y₀ := by
    apply V.1.ι.isOpenEmbedding.isInducing.specializes_iff.mpr
    exact hs
  exact ⟨⟨V,hxV,y₀,T.U,hspecial.mem_open T.U.1.isOpen T.mem,T.mem,n,T.v,T.etale,
    ⟨e,hei⟩,hD,hno⟩⟩

/-- The SNC chart and its exact coframe apply to every point on the actual
Hironaka resolution of the chosen open immersion. -/
theorem ResolvedOpen.exactChart {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
    {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f) (x : R.sequence.last) :
    Nonempty (SncChartAt R.toBase
      (fun i : R.boundary.support.genericPoints => vanishingIdeal (TopologicalSpace.Closeds.closure {(i : R.sequence.last)})) x) := by
  have := R.smooth
  have := R.proper
  let := R.toBase.isNoetherian_of_field
  exact exists_sncChartAt R.toBase R.boundary.componentFamily
    ((Hironaka.Sequence.isSncBoundary_iff_isSnc_componentFamily R.toBase R.boundary).mp R.snc) x

end
end BinomialPowerSums.BoundaryResolution
