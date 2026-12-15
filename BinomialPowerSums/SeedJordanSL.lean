import BinomialPowerSums.SymplecticTransvectionGeneration
import BinomialPowerSums.SeedGaloisAction
import Mathlib.Tactic.FinCases

/-!
# A generation criterion in dimension two

A nontrivial square-zero direction gives a line of symplectic
transvections. In a plane the available axes form a subspace: two
orthogonal nonzero vectors are proportional. The subspace is stable
under conjugation, so irreducibility supplies all the axes. Symplectic
generation now gives every determinant-one matrix.
-/

namespace BinomialPowerSums.SeedJordanSL

open SymplecticVectorOrbit SymplecticTransvectionClosure SymplecticTransvectionGeneration
noncomputable section
set_option maxHeartbeats 600000

abbrev V := Fin 2 → ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/-- The determinant pairing in the ordered coordinate basis. -/
def area : LinearMap.BilinForm ℂ V where
  toFun x :=
    { toFun := fun y => x 0 * y 1 - x 1 * y 0
      map_add' := fun a b => by simp only [Pi.add_apply]; ring
      map_smul' := fun a b => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change (x + y) 0 * v 1 - (x + y) 1 * v 0 =
      (x 0 * v 1 - x 1 * v 0) + (y 0 * v 1 - y 1 * v 0)
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    apply LinearMap.ext
    intro v
    change (a • x) 0 * v 1 - (a • x) 1 * v 0 = a • (x 0 * v 1 - x 1 * v 0)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem area_apply (x y : V) : area x y = x 0 * y 1 - x 1 * y 0 := rfl

theorem alternating : area.IsAlt := by
  intro v
  rw [area_apply]; ring

theorem nondegenerate : area.Nondegenerate := by
  constructor
  · intro x hx
    have h₀ := hx ![0,1]
    have h₁ := hx ![1,0]
    simp [area_apply] at h₀ h₁
    funext i
    fin_cases i <;> simp [h₀,h₁]
  · intro x hx
    have h₀ := hx ![0,1]
    have h₁ := hx ![1,0]
    simp [area_apply] at h₀ h₁
    funext i
    fin_cases i <;> simp [h₀,h₁]

theorem preserves {A : M} (ha : A.det = 1) (x y : V) :
    area (A.mulVec x) (A.mulVec y) = area x y := by
  calc
    _ = A.det * area x y := by
      simp only [area_apply, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [ha, one_mul]

private theorem expansion (x y z : V) : area x z • y = area y z • x + area x y • z := by
  funext i
  fin_cases i <;> simp only [area_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    Fin.zero_eta,Fin.reduceFinMk] <;> ring

private theorem proportional {x y : V} (hx : x ≠ 0) (hxy : area x y = 0) :
    ∃ a : ℂ, y = a • x := by
  obtain ⟨z,hz⟩ : ∃ z, area x z ≠ 0 := by
    by_contra! h
    exact hx (nondegenerate.1 x h)
  have he := expansion x y z
  rw [hxy,zero_smul,add_zero] at he
  refine ⟨(area x z)⁻¹ * area y z, ?_⟩
  rw [mul_smul, ← he, inv_smul_smul₀ hz]

/-- Realize an invertible two-by-two matrix as a linear automorphism. -/
def action : Mˣ →* (V ≃ₗ[ℂ] V) where
  toFun g :=
    { g.val.mulVecLin with
      invFun := (g⁻¹).val.mulVec
      left_inv := by
        intro x
        change (g⁻¹).val.mulVec (g.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
      right_inv := by
        intro x
        change g.val.mulVec ((g⁻¹).val.mulVec x) = x
        rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec] }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact Matrix.one_mulVec x
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    exact (Matrix.mulVec_mulVec x g.val k.val).symm

theorem action_apply (g : Mˣ) (x : V) : action g x = g.val.mulVec x := rfl

variable (G : Subgroup Mˣ)

private theorem first_axis (N : M) (hne : N ≠ 0) (hsq : N^2 = 0)
    (hu : ∀ t : ℂ, ∃ g ∈ G, g.val = 1 + t • N) :
    ∃ v : V, v ≠ 0 ∧ Axis area alternating (G.map action) v := by
  obtain ⟨y,hy⟩ : ∃ y, N.mulVec y ≠ 0 := by
    by_contra! h
    apply hne
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [h, Matrix.zero_mulVec]
  let v := N.mulVec y
  have hv : N.mulVec v = 0 := by
    rw [show v = N.mulVec y from rfl, Matrix.mulVec_mulVec, ← pow_two, hsq, Matrix.zero_mulVec]
  have hd : area v y ≠ 0 := by
    intro h
    obtain ⟨c,hc⟩ := proportional hy h
    apply hy
    rw [hc,Matrix.mulVec_smul,hv,smul_zero]
  have hrow (x : V) : area v y • N.mulVec x = area v x • v := by
    rw [← Matrix.mulVec_smul, expansion v x y, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hv, smul_zero, zero_add]
  refine ⟨v, hy, fun t => ?_⟩
  obtain ⟨g,hg,he⟩ := hu (t * area v y)
  refine ⟨g,hg,?_⟩
  apply LinearEquiv.ext
  intro x
  rw [action_apply, he, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    transvection_apply, mul_smul, hrow, mul_smul]

private def axisSpace : Submodule ℂ V where
  carrier := {v | Axis area alternating (G.map action) v}
  zero_mem' := zero_axis _ _ _
  add_mem' := by
    intro x y hx hy
    by_cases he : area y x = 0
    · by_cases hz : y = 0
      · rwa [hz,add_zero]
      obtain ⟨c, hc⟩ := proportional hz he
      rw [hc, show c • y + y = (c+1) • y by rw [add_smul, one_smul]]
      exact smul_axis _ _ _ hy _
    · exact add_axis_of_pair_ne_zero _ _ _ hx hy he
  smul_mem' := fun c _ hv => smul_axis _ _ _ hv c

/-- An irreducible determinant-one subgroup containing a complete
nontrivial unipotent subgroup contains every matrix in SL₂(ℂ). -/
theorem full
    (hirr : ∀ S : Submodule ℂ (Fin 2 → ℂ),
      (∀ g ∈ G, ∀ x ∈ S, g.val.mulVec x ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdet : ∀ g ∈ G, g.val.det = 1)
    (N : M) (hne : N ≠ 0) (hsq : N^2 = 0)
    (hu : ∀ t : ℂ, ∃ g ∈ G, g.val = 1 + t • N)
    (A : M) (ha : A.det = 1) : ∃ g ∈ G, g.val = A := by
  have hs : axisSpace G = ⊤ := by
    have hstable : ∀ g ∈ G, ∀ x ∈ axisSpace G, g.val.mulVec x ∈ axisSpace G := by
      intro g hg x hx
      exact conjugate_axis area alternating (G.map action) (action g)
        ⟨g,hg,rfl⟩ (preserves (hdet g hg)) hx
    rcases hirr _ hstable with hb|ht
    · obtain ⟨v,hv,hax⟩ := first_axis G N hne hsq hu
      have hmem : v ∈ axisSpace G := hax
      exact (hv (by simpa only [hb, Submodule.mem_bot] using hmem)).elim
    · exact ht
  have hall (x : V) : Axis area alternating (G.map action) x := by
    change x ∈ axisSpace G
    rw [hs]; exact Submodule.mem_top
  have hi : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [ha]; exact isUnit_one)
  have ha' : action hi.unit ∈ G.map action :=
    isometry_mem area alternating nondegenerate _ hall _ (preserves ha)
  obtain ⟨g,hg,he⟩ := ha'
  refine ⟨g,hg,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  exact congrArg (fun e : V ≃ₗ[ℂ] V => e (Pi.single j 1)) he

end
end BinomialPowerSums.SeedJordanSL
