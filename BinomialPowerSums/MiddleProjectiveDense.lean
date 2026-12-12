import BinomialPowerSums.MiddleProjectiveOpen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Density and smooth projective compactification on the quadratic branch -/

namespace BinomialPowerSums.DixonElliptic.SignedTorus

open AlgebraicGeometry CategoryTheory FullAffine ProjectiveModel
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] (d t : k)

theorem chart_dense (ht : t ≠ 0) : IsDominant (chartMap t false ht) := by
  have hdom : IsDomain (Ring t) :=
    inferInstanceAs (IsDomain (curve t).toAffine.CoordinateRing)
  have hy : y t ≠ 0 := by
    have he : equation (algebraMap k k t) 0 (-t) = 0 := by
      simp [equation]
      ring
    intro h
    have hh := congrArg (pointMap t 0 (-t) he) h
    rw [pointMap_y, map_zero] at hh
    exact neg_ne_zero.mpr ht hh
  have hn : (PrimeSpectrum.basicOpen (y t) : Set (PrimeSpectrum (Ring t))).Nonempty :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, hy⟩
  have hd := (PrimeSpectrum.basicOpen (y t)).isOpen.dense hn
  have hf := chart_open t false ht
  constructor
  intro p
  obtain ⟨s,a,rfl⟩ := (cover t ht).exists_eq p
  change Bool at s
  cases s
  · exact subset_closure (Set.mem_range_self _)
  · change (chartMap t true ht) a ∈ closure (Set.range (chartMap t false ht))
    apply map_mem_closure (chartMap t true ht).continuous (hd a)
    intro x hx
    rw [← chart_intersection t true ht] at hx
    exact hx

variable [CharZero k]

/-- A point above y = -1 over the algebraic closure. This gives a
nonempty torus over every field of characteristic zero. -/
theorem coord_nontrivial : Nontrivial (Coord d) := by
  let L := AlgebraicClosure k
  let D := algebraMap k L d
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (D^2+16) (by decide : 0 < 2)
  let x := (D+w)/4
  have he : 2*x^2 - D*x - 2 = 0 := by
    unfold x
    linear_combination hw / 8
  have hx : x ≠ 0 := by
    intro hz
    rw [hz] at he
    norm_num at he
  have hval : value x (-1) x⁻¹ (-1) = D := by
    unfold value
    apply (isUnit_iff_ne_zero.mpr hx).mul_right_cancel
    linear_combination he - 2 * inv_mul_cancel₀ hx
  let P : Point (algebraMap k L d) := ⟨x,-1,x⁻¹,-1,mul_inv_cancel₀ hx,by ring,hval⟩
  exact (ofPoint d P).toRingHom.domain_nontrivial

theorem inclusion_dense (ht : d^2*t = -1) : IsDominant (inclusion d t ht) := by
  have hdom : IsDomain (Ring t) :=
    inferInstanceAs (IsDomain (curve t).toAffine.CoordinateRing)
  have hn := coord_nontrivial d
  let φ := Spec.map (CommRingCat.ofHom (projection d t ht).toRingHom)
  have ho : IsOpenImmersion φ := projection_open d t ht (by norm_num)
  have hd : IsDominant φ := ⟨φ.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  have hc := chart_dense t (parameter_ne_zero d t ht)
  unfold inclusion
  infer_instance

/-- The map embeds the entire branch as a dense open in the smooth proper
plane cubic. The open immersion uses both Weierstrass coordinates,
and is defined without inverting the vertical partial derivative. -/
theorem compactification (ht : d^2*t = -1) (hΔ : t^3*(1-27*t) ≠ 0) :
    IsOpenImmersion (inclusion d t ht) ∧ IsDominant (inclusion d t ht) ∧
    inclusion d t ht ≫ toBase t = Spec.map (CommRingCat.ofHom (algebraMap k (Coord d))) ∧
    Smooth (toBase t) ∧ IsProper (toBase t) ∧
    IsClosedImmersion (ReducedCharts.inclusion (closedLocus t)) :=
  ⟨inclusion_open d t ht (by norm_num), inclusion_dense d t ht, inclusion_over d t ht,
    (smooth_proper t hΔ).1, (smooth_proper t hΔ).2, inferInstance⟩

end
end BinomialPowerSums.DixonElliptic.SignedTorus
