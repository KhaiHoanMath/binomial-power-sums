import BinomialPowerSums.KatzCoherentPolynomial

/-!
# Coherence survives kernels and finite direct sums

The kernel construction uses localization on the source to lift a section,
then multiplies the lift by a further power to put it in the kernel. At
the vertices the polynomial-ring model gives finiteness by Noetherianity.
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

namespace Action
variable {A : Action F} {B : Action G} {f : Presheaf.Hom F G}

def polyApp (hf : A.Compatible B f) (i : σ) :
    letI := A.polyModule i
    letI := B.polyModule i
    F.M {i} →ₗ[MvPolynomial σ R] G.M {i} := by
  let _ := A.polyModule i
  let _ := B.polyModule i
  refine { toFun := f.app {i}, map_add' := map_add _, map_smul' := ?_ }
  intro p x
  simp only [RingHom.id_apply]
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [A.poly_monomial,B.poly_monomial,map_smul,hf (admissible_weight _ m)]
  | add p q hp hq => rw [add_smul,add_smul,map_add,hp,hq]

def ker (hf : A.Compatible B f) : Action f.ker where
  act s a := by
    classical
    exact if h : Admissible s a then
      ((A.act s a).comp (f.incl.app s)).codRestrict (LinearMap.ker (f.app s)) fun x => by
        change f.app s (A.act s a x.val) = 0
        rw [hf h,show f.app s x.val = 0 from x.prop,map_zero]
    else 0
  one s x := by
    apply Subtype.ext
    simp only [dif_pos (admissible_zero _)]
    exact A.one _ _
  add ha hb x := by
    apply Subtype.ext
    simp only [dif_pos (ha.add hb),dif_pos ha,dif_pos hb]
    exact A.add ha hb _
  nat ha h x := by
    apply Subtype.ext
    simp only [dif_pos (ha.mono h),dif_pos ha]
    exact A.nat ha h _

omit [LinearOrder σ] in
theorem ker_compatible (hf : A.Compatible B f) : (ker hf).Compatible A f.incl := by
  intro s w hw x
  simp only [ker,dif_pos hw]
  rfl

theorem coherent_ker [IsNoetherianRing R] (hA : A.Coherent) (hB : B.Coherent)
    (hf : A.Compatible B f) : (ker hf).Coherent where
  empty x := Subtype.ext (hA.empty x.val)
  fg i := by
    let _ := (ker hf).polyModule i
    let _ := A.polyModule i
    have : Module.Finite (MvPolynomial σ R) (F.M {i}) := A.finite_polyModule i (hA.fg i)
    exact (ker hf).generated_of_finite i
      (Module.Finite.of_injective (polyApp (ker_compatible hf) i) (fun _ _ h => Subtype.ext h))
  extend := by
    intro s i hi j x
    let h := subset_insert j s
    have hr := admissible_ratio hi j
    obtain ⟨n,y,hy⟩ := hA.extend hi j x.val
    have hfy : G.res h (f.app s y) = 0 := by
      rw [←f.natural,hy,hf ((hr.mono h).nsmul n),show f.app _ x.val = 0 from x.prop,map_zero]
    obtain ⟨m,hm⟩ := hB.kill hi j _ hfy
    have hz : f.app s (A.act s (m • ratio i j) y) = 0 := by rw [hf (hr.nsmul m),hm]
    refine ⟨m+n,⟨_,hz⟩,?_⟩
    apply Subtype.ext
    change F.res h (A.act s (m • ratio i j) y) =
      f.incl.app _ ((ker hf).act _ ((m+n) • ratio i j) x)
    rw [ker_compatible hf ((hr.mono h).nsmul _),←A.nat (hr.nsmul m),hy,
      add_smul,A.add ((hr.mono h).nsmul m) ((hr.mono h).nsmul n)]
    rfl
  kill := by
    intro s i hi j y hy
    obtain ⟨n,hn⟩ := hA.kill hi j y.val (congrArg Subtype.val hy)
    refine ⟨n,Subtype.ext ?_⟩
    change f.incl.app _ ((ker hf).act _ (n • ratio i j) y) = 0
    rw [ker_compatible hf ((admissible_ratio hi j).nsmul _)]
    exact hn

end Action

end
end BinomialPowerSums.KatzCoherent
