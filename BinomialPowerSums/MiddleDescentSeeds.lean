import BinomialPowerSums.MiddleDescentReduced
import BinomialPowerSums.MiddleDescentCover
import BinomialPowerSums.MiddleConstituentAffineSeeds

/-! # The degree-zero obstruction for arbitrary smooth varieties

For a smooth finite-type scheme over ℚ(z), the global degree-zero
Gauss–Manin connection embeds horizontally into a finite product of
the corresponding affine connections. This proves finite dimensionality
and separation by finite point evaluations without hypotheses on
affine charts or projectivity.

Thus for each seed family at every exponent at least three, a least
scalar equation admits no realization in degree zero on any smooth
finite-type scheme. At exponent three this is the full lower bound.
-/

namespace BinomialPowerSums.MiddleDescent
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient CentralBinomialGeometry DifferentialBound
open AffineZeroEvaluation
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

private abbrev H {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) :=
  DivisorialLog.hypercohomology (sheafDeRhamComplex p) 0

private theorem affine_input (A : Type) [CommRing A] [Algebra K A]
    (f : Spec (.of A) ⟶ Spec (.of K)) [Smooth f]
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    FiniteDimensional K (H f) ∧ (gaussManinConnection f 0).DetectedOnAffineCharts := by
  subst f
  have : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))) from inferInstance))
  have := reduced_smooth K A
  exact ⟨finite_hypercohomology_zero A, detected A⟩

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]

private theorem affine_chart (A : CommRingCat.{0}) (j : Spec A ⟶ X) [IsOpenImmersion j] :
    FiniteDimensional K (H (j ≫ p)) ∧
    (gaussManinConnection (j ≫ p) 0).DetectedOnAffineCharts ∧
    (gaussManinConnection p 0).Horizontal (gaussManinConnection (j ≫ p) 0)
      (restriction j p 0) := by
  let φ := Spec.preimage (j ≫ p)
  let : Algebra K A := φ.hom.toAlgebra
  have hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) :=
    (Spec.map_preimage (j ≫ p)).symm
  obtain ⟨h₁,h₂⟩ := affine_input A (j ≫ p) hj
  exact ⟨h₁,h₂,affine_horizontal A p j hj 0⟩

private theorem descent {ι : Type} [Finite ι] (A : ι → CommRingCat.{0})
    (f : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hc : ⨆ i, (f i).opensRange = ⊤) :
    FiniteDimensional K (H p) ∧ (gaussManinConnection p 0).DetectedOnAffineCharts := by
  have hc' (i : ι) := affine_chart p (A i) (f i)
  have fin (i : ι) : FiniteDimensional K (H (f i ≫ p)) := (hc' i).1
  let g : H p →ₗ[K] (∀ i, H (f i ≫ p)) := LinearMap.pi fun i => restriction (f i) p 0
  have hi : Function.Injective g :=
    (injective_iff_map_eq_zero _).mpr fun x h => jointly_injective p f hc x (congrFun h)
  refine ⟨FiniteDimensional.of_injective _ hi, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := not_forall.mp (mt (jointly_injective p f hc x) hx)
  obtain ⟨B,_,_,_,_,r,hr,hne⟩ := (hc' i).2.1 _ hi
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,
    r.comp (restriction (f i) p 0),?_,hne⟩
  intro y
  exact (hr (restriction (f i) p 0 y)).trans
    (congrArg (fun b => r b • KaehlerDifferential.D ℤ B (algebraMap K B RatFunc.X))
      ((hc' i).2.2 y).symm)

variable [QuasiCompact p]

/-- The finiteness and affine detection statements in degree zero
for a smooth, quasi-compact morphism to the parameter field. -/
theorem finite_and_detected :
    FiniteDimensional K (DivisorialLog.hypercohomology (sheafDeRhamComplex p) 0) ∧
      (gaussManinConnection p 0).DetectedOnAffineCharts := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let U := X.affineCover.finiteSubcover
  let A (i : U.I₀) := Γ(U.X i, ⊤)
  let j (i : U.I₀) : Spec (A i) ⟶ X := (U.X i).isoSpec.inv ≫ U.f i
  have hopen (i : U.I₀) : IsOpenImmersion (j i) := by unfold j; infer_instance
  have hc : ⨆ i, (j i).opensRange = ⊤ := by
    simp only [j, Scheme.Hom.opensRange_comp_of_isIso, U.iSup_opensRange]
  exact descent p A j hc

/-- All scalar solutions on degree-zero constituents are algebraic
over the parameter field in any solution field without new constants. -/
theorem solution_algebraic
    {F : Type*} [Field F] [Algebra K F] [Differential F] [DifferentialAlgebra K F]
    [Differential.ContainConstants K F]
    {W : Type} [AddCommGroup W] [Module K W] {E : Connection K W}
    (hE : E.IsSubquotientOf (gaussManinConnection p 0)) {g : W →ₗ[K] F}
    (hg : E.IsSolution g) (x : W) : IsAlgebraic K (g x) := by
  obtain ⟨hf,hd⟩ := finite_and_detected p
  exact hd.separates.algebraic hE hg x

/-- Degree-zero exclusion in Proposition 11.3. Both families are
covered, with no geometric input beyond smoothness and quasi-compactness. -/
theorem higher_seeds_exclude_degree_zero {r : ℕ} (hr : 3 ≤ r)
    {u : ℕ → ℚ} (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p 0) := by
  obtain ⟨hf,hd⟩ := finite_and_detected p
  exact higher_seeds_exclude_degree_zero_of_charts hr hu hμ hM hl p hd

end
end BinomialPowerSums.MiddleDescent
