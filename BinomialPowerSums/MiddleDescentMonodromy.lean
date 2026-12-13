import BinomialPowerSums.MiddleDescentOrder

/-! # Finite monodromy in degree zero

Over an algebraically closed differential extension a finite point
evaluation factors through a connection with a full set of periodic
solutions. Separating evaluations therefore yield a basis of periodic
solutions. A common period fixes every solution when the automorphism
fixes constants.
-/

namespace BinomialPowerSums.MiddleDescent
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient EtaleFieldGaussManin
open scoped Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
attribute [local instance 2500] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Differential Ω]
    [DifferentialAlgebra K Ω] [IsAlgClosed Ω]
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c : Ω, c′ = 0 → σ c = c)
    {V : Type} [AddCommGroup V] [Module K V] {D : Connection K V}

private def periodic (D : Connection K V) :=
  {u : V →ₗ[K] Ω | D.IsSolution u ∧ ∃ m : ℕ, 0 < m ∧ ∀ x, (σ ^ m) (u x) = u x}

include hσ in
private theorem point_span (h : D.SeparatedByFinitePoints) {x : V} (hx : x ≠ 0) :
    ∃ f : V →ₗ[K] K, (Algebra.linearMap K Ω).comp f ∈ Submodule.span Ω (periodic σ D) ∧
      f x ≠ 0 := by
  obtain ⟨L,_,_,_,P,p,hp,he,hx'⟩ := h x hx
  have : Smooth (fieldStructureMap L) := (finite_field_projective L).1
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable _ _
  let e := fieldEquiv L
  let q := e.symm.toLinearMap.comp p
  have hq : D.Horizontal (fieldH0 L) q := by
    intro y
    apply e.injective
    change e (e.symm (p (D.deriv y))) = e ((fieldH0 L).deriv (e.symm (p y)))
    rw [e.apply_symm_apply, he]
    exact ((fieldEquiv_deriv L P hp (e.symm (p y))).trans
      (congrArg P (e.apply_symm_apply (p y)))).symm
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_ne_zero K hx'
  refine ⟨ψ.comp p,?_,hψ⟩
  let g := (Algebra.linearMap K Ω).comp (ψ.comp e.toLinearMap)
  have hg : g.comp q = (Algebra.linearMap K Ω).comp (ψ.comp p) := by
    ext y
    exact congrArg (fun a => algebraMap K Ω (ψ a)) (e.apply_symm_apply (p y))
  rw [← hg]
  obtain ⟨hfull,m,hm,hper⟩ := fieldH0_monodromy L σ hσ
  have hg' := hfull g
  clear hg
  clear_value g
  induction hg' using Submodule.span_induction with
  | mem f hf =>
    refine Submodule.subset_span ⟨Connection.IsSolution.comp hf hq,m,hm,?_⟩
    intro y
    exact sub_eq_zero.mp (hper f hf (q y))
  | zero => rw [LinearMap.zero_comp]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [LinearMap.add_comp]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ a ha

variable [FiniteDimensional K V]

include hσ in
private theorem periodic_span (h : D.SeparatedByFinitePoints) (g : V →ₗ[K] Ω) :
    g ∈ Submodule.span Ω (periodic σ D) := by
  let T := Submodule.span Ω (periodic σ D)
  let S := T.restrictScalars K |>.comap
    (LinearMap.compRight K (Algebra.linearMap K Ω))
  have hs : S = ⊤ := by
    rw [← Submodule.span_eq S]
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    exact point_span σ hσ h hx
  let b := Module.finBasis K V
  have he : g = ∑ i, g (b i) • (Algebra.linearMap K Ω).comp (b.coord i) := by
    ext x
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Algebra.smul_def, mul_comm]
    rfl
  rw [he]
  exact T.sum_mem fun i _ => T.smul_mem _ (show b.coord i ∈ S by rw [hs]; exact Submodule.mem_top)

include hσ in
/-- A finite power of the given automorphism fixes all scalar solutions. -/
theorem finite_points_monodromy (h : D.SeparatedByFinitePoints) :
    D.FullSolutions Ω ∧ D.MonodromyBound σ 1 := by
  classical
  have hs := periodic_span σ hσ h
  constructor
  · exact fun g => Submodule.span_mono (s := periodic σ D) (fun _ hu => hu.1) (hs g)
  let u := fun f : periodic σ D => f.val
  obtain ⟨ι,b,_,hsp,hli⟩ := exists_linearIndependent' Ω u
  let v := u ∘ b
  have hv (i : ι) : D.IsSolution (v i) := (b i).property.1
  have hper (i : ι) : ∃ m : ℕ, 0 < m ∧ ∀ x, (σ ^ m) (v i x) = v i x := (b i).property.2
  choose m hm hfix using hper
  have : Finite ι := hli.finite
  let := Fintype.ofFinite ι
  let d := ∏ i, m i
  have hd (i : ι) (x : V) : (σ ^ d) (v i x) = v i x := by
    have hdiv : m i ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c,hc⟩ := hdiv
    rw [hc, pow_mul, AlgEquiv.coe_pow]
    exact Function.iterate_fixed (hfix i x) c
  refine ⟨d,Finset.prod_pos (fun i _ => hm i),?_⟩
  intro f hf x
  have hmem : f ∈ Submodule.span Ω (Set.range v) := by
    rw [show Set.range v = Set.range (u ∘ b) from rfl,hsp]
    have he : Set.range u = periodic σ D := Subtype.range_val
    rw [he]
    exact hs f
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  change ∑ i ∈ a.support, a i • v i = f at ha
  have hc := Connection.constants_of_solution_sum a.support a v hv hli (ha.symm ▸ hf)
  change (σ ^ d) (f x) - f x = 0
  rw [sub_eq_zero, ← ha, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have ha' : (σ ^ d) (a i) = a i := by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed (hσ _ (hc i hi)) d
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul, ha', hd]

include hσ in
theorem degree_zero_monodromy {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] [QuasiCompact p] :
    (gaussManinConnection p 0).FullSolutions Ω ∧
    (gaussManinConnection p 0).MonodromyBound σ 1 := by
  obtain ⟨hf,hd⟩ := finite_and_detected p
  exact finite_points_monodromy σ hσ hd.separates

include hσ in
theorem open_monodromy_below_one : OpenMonodromyBelow σ 1 := by
  intro j hj X p _ _ _
  obtain rfl : j = 0 := by omega
  exact degree_zero_monodromy σ hσ p

end
end BinomialPowerSums.MiddleDescent
