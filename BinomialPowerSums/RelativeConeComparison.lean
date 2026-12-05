import BinomialPowerSums.RelativeTopDeRham
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

/-! # Relative cocycles and the kernel of restriction

First we compare cocycles and coboundaries in the mapping fiber of a
degreewise surjective restriction map with those in its kernel. For a
polar-open affine line and its two endpoint faces, the comparison gives
an explicit linear equivalence on degree-one cohomology.
-/

namespace BinomialPowerSums.RelativeCone

noncomputable section

variable {K : Type*} [Field K]

section Cocycles

variable {A₀ A₁ A₂ A₃ B₀ B₁ B₂ : Type*}
  [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]

/-- Every mapping-fiber cocycle is cohomologous to one whose face component
is zero. The witness is the coboundary of a lift of its face component. -/
theorem cocycle_representative
    (d : A₁ →+ A₂) (d' : A₂ →+ A₃) (e : B₁ →+ B₂)
    (r : A₁ →+ B₁) (r' : A₂ →+ B₂)
    (hdd : ∀ u, d' (d u) = 0) (hcomm : ∀ u, r' (d u) = e (r u))
    (hr : Function.Surjective r) {a : A₂} {b : B₁} (ha : d' a = 0) (hb : r' a = e b) :
    ∃ z : A₂, d' z = 0 ∧ r' z = 0 ∧ ∃ u : A₁, a-z = d u ∧ b = r u := by
  obtain ⟨u,hu⟩ := hr b
  exact ⟨a - d u, by simp [ha,hdd], by simp [hb,hcomm,hu], u, by simp, hu.symm⟩

/-- A cocycle with zero face component is a mapping-fiber coboundary exactly
when it has a primitive in the kernel of restriction. This is the injectivity
part of the comparison and applies in any cohomological degree. -/
theorem coboundary_iff_relative
    (d₀ : A₀ →+ A₁) (d : A₁ →+ A₂) (e : B₀ →+ B₁)
    (r₀ : A₀ →+ B₀) (r : A₁ →+ B₁)
    (hdd : ∀ u, d (d₀ u) = 0) (hcomm : ∀ u, r (d₀ u) = e (r₀ u))
    (hr : Function.Surjective r₀) (a : A₂) :
    (∃ u : A₁, ∃ v : B₀, d u = a ∧ r u - e v = 0) ↔
      ∃ u : A₁, d u = a ∧ r u = 0 := by
  constructor
  · rintro ⟨u,v,hu,hv⟩
    obtain ⟨w,hw⟩ := hr v
    exact ⟨u - d₀ w, by simp [hu,hdd], by simpa [hcomm,hw] using hv⟩
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,0,hu,by simp [hv]⟩

end Cocycles

section Cohomology

variable {A₀ A₁ A₂ A₃ B₀ B₁ B₂ : Type*}
  [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
  [Module K A₀] [Module K A₁] [Module K A₂] [Module K A₃]
  [Module K B₀] [Module K B₁] [Module K B₂]

/-- Cocycles in the kernel of a restriction map. -/
def kernelCycles (d' : A₂ →ₗ[K] A₃) (r' : A₂ →ₗ[K] B₂) : Submodule K A₂ :=
  LinearMap.ker d' ⊓ LinearMap.ker r'

/-- Cocycles in the mapping fiber, with sign convention
`(a,b) ↦ (da, r a - db)`. -/
def coneCycles (d' : A₂ →ₗ[K] A₃) (r' : A₂ →ₗ[K] B₂) (e' : B₁ →ₗ[K] B₂) :
    Submodule K (A₂ × B₁) :=
  LinearMap.ker (d'.comp (LinearMap.fst K A₂ B₁)) ⊓
    LinearMap.ker (r'.comp (LinearMap.fst K A₂ B₁) - e'.comp (LinearMap.snd K A₂ B₁))

def coneBoundary (d : A₁ →ₗ[K] A₂) (r : A₁ →ₗ[K] B₁) (e : B₀ →ₗ[K] B₁) :
    (A₁ × B₀) →ₗ[K] (A₂ × B₁) :=
  (d.comp (LinearMap.fst K _ _)).prod
    (r.comp (LinearMap.fst K _ _) - e.comp (LinearMap.snd K _ _))

/-- Cohomology in an arbitrary degree of the mapping fiber. -/
abbrev ConeCohomology (d : A₁ →ₗ[K] A₂) (d' : A₂ →ₗ[K] A₃)
    (r : A₁ →ₗ[K] B₁) (r' : A₂ →ₗ[K] B₂) (e : B₀ →ₗ[K] B₁) (e' : B₁ →ₗ[K] B₂) :=
  (coneCycles d' r' e') ⧸ (LinearMap.range (coneBoundary d r e)).comap (coneCycles d' r' e').subtype

/-- Cohomology in the same degree of the complex of forms vanishing on the boundary. -/
abbrev KernelCohomology (d : A₁ →ₗ[K] A₂) (d' : A₂ →ₗ[K] A₃)
    (r : A₁ →ₗ[K] B₁) (r' : A₂ →ₗ[K] B₂) :=
  (kernelCycles d' r') ⧸ ((LinearMap.ker r).map d).comap (kernelCycles d' r').subtype

private def inclusionOnCycles (d' : A₂ →ₗ[K] A₃) (r' : A₂ →ₗ[K] B₂) (e' : B₁ →ₗ[K] B₂) :
    kernelCycles d' r' →ₗ[K] coneCycles d' r' e' where
  toFun z := ⟨(z.1,0), z.2.1, by change r' z.1 - e' 0 = 0; rw [map_zero, sub_zero]; exact z.2.2⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- For a cochain map which is surjective in the two preceding degrees,
forms vanishing on the boundary and the relative mapping fiber have
canonically isomorphic cohomology in the given degree. -/
def kernelConeEquiv
    (d₀ : A₀ →ₗ[K] A₁) (d : A₁ →ₗ[K] A₂) (d' : A₂ →ₗ[K] A₃)
    (r₀ : A₀ →ₗ[K] B₀) (r : A₁ →ₗ[K] B₁) (r' : A₂ →ₗ[K] B₂)
    (e : B₀ →ₗ[K] B₁) (e' : B₁ →ₗ[K] B₂)
    (h₀ : ∀ u, d (d₀ u) = 0) (h₁ : ∀ u, d' (d u) = 0)
    (hc₀ : ∀ u, r (d₀ u) = e (r₀ u)) (hc₁ : ∀ u, r' (d u) = e' (r u))
    (hs₀ : Function.Surjective r₀) (hs₁ : Function.Surjective r) :
    KernelCohomology d d' r r' ≃ₗ[K] ConeCohomology d d' r r' e e' := by
  let Z := coneCycles d' r' e'
  let W := (LinearMap.range (coneBoundary d r e)).comap Z.subtype
  let L := W.mkQ.comp (inclusionOnCycles d' r' e')
  have hker : ((LinearMap.ker r).map d).comap (kernelCycles d' r').subtype = LinearMap.ker L := by
    ext z
    change (∃ u, r u = 0 ∧ d u = z.1) ↔ Submodule.Quotient.mk (inclusionOnCycles d' r' e' z) = (0 : Z ⧸ W)
    rw [Submodule.Quotient.mk_eq_zero]
    change _ ↔ ∃ v : A₁ × B₀, (d v.1, r v.1 - e v.2) = (z.1,0)
    simp only [Prod.exists,Prod.mk.injEq]
    exact (exists_congr (fun _ => and_comm)).trans
      (coboundary_iff_relative d₀.toAddMonoidHom d.toAddMonoidHom e.toAddMonoidHom
        r₀.toAddMonoidHom r.toAddMonoidHom h₀ hc₀ hs₀ z.1).symm
  have hsurj : Function.Surjective L := by
    intro x
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a,ha,hr,u,hu,hb⟩ := cocycle_representative d.toAddMonoidHom d'.toAddMonoidHom
      e'.toAddMonoidHom r.toAddMonoidHom r'.toAddMonoidHom h₁ hc₁ hs₁ z.2.1 (sub_eq_zero.mp z.2.2)
    change z.1.1 - a = d u at hu
    change z.1.2 = r u at hb
    refine ⟨⟨a,ha,hr⟩, (Submodule.Quotient.eq' W).mpr ?_⟩
    change ∃ v : A₁ × B₀, (d v.1,r v.1 - e v.2) = (-(a,0) + z.1)
    refine ⟨(u,0), Prod.ext ?_ ?_⟩
    · change d u = -a + z.1.1
      rw [← hu]
      abel
    · change r u - e 0 = -0 + z.1.2
      simp [hb]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (L.quotKerEquivOfSurjective hsurj)

end Cohomology

section TwoTerm

variable {A B E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    [Module K A] [Module K B] [Module K E]

/-- In a two-term de Rham complex with a zero-dimensional boundary, top
cocycles are an ambient form and boundary values. A function has coboundary
`(d a, r a)` for the mapping-fiber differential. -/
abbrev ConeTop (d : A →ₗ[K] B) (r : A →ₗ[K] E) := (B × E) ⧸ LinearMap.range (d.prod r)

def includeTop (d : A →ₗ[K] B) (r : A →ₗ[K] E) : B →ₗ[K] ConeTop d r :=
  (LinearMap.range (d.prod r)).mkQ.comp (LinearMap.inl K B E)

theorem includeTop_zero_iff (d : A →ₗ[K] B) (r : A →ₗ[K] E) (b : B) :
    includeTop d r b = 0 ↔ ∃ a : A, d a = b ∧ r a = 0 := by
  change Submodule.Quotient.mk (b,0) = (0:ConeTop d r) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact exists_congr (fun _ => Iff.of_eq (Prod.mk.injEq ..))

theorem includeTop_surjective (d : A →ₗ[K] B) (r : A →ₗ[K] E) (hr : Function.Surjective r) :
    Function.Surjective (includeTop d r) := by
  intro c
  obtain ⟨⟨b,e⟩,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨u,hu⟩ := hr e
  refine ⟨b-d u, ?_⟩
  apply (Submodule.Quotient.eq' _).mpr
  refine ⟨u, Prod.ext ?_ ?_⟩
  · change d u = -(b-d u) + b
    abel
  · simpa using hu

/-- Boundary primitives of one lower degree contribute no additional top
coboundaries if they lift and the two exterior derivatives compose to zero. -/
theorem range_coneBoundary {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Module K G] [Module K H] (d : A →ₗ[K] B) (r : A →ₗ[K] E)
    (lower : G →ₗ[K] A) (trace : G →ₗ[K] H) (e : H →ₗ[K] E)
    (hs : Function.Surjective trace) (hdd : ∀ w, d (lower w) = 0)
    (hc : ∀ w, r (lower w) = e (trace w)) :
    LinearMap.range (coneBoundary d r e) = LinearMap.range (d.prod r) := by
  ext y
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨w,hw⟩ := hs b
    exact ⟨a-lower w, Prod.ext (by change d (a-lower w) = d a; simp [hdd])
      (by change r (a-lower w) = r a - e b; rw [map_sub,hc,hw])⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(a,0), Prod.ext rfl (by change r a - e 0 = r a; simp)⟩

end TwoTerm

section Interval

open BinomialPowerSums.RelativeTopDeRham
variable {A : Type*} [CommRing A] [Algebra K A]

/-- The restriction of an interval function to both endpoint coordinate rings. -/
def endpoints (x : A) : A →ₗ[K]
    (A ⧸ Ideal.span ({x} : Set A)) × (A ⧸ Ideal.span ({1-x} : Set A)) :=
  (Ideal.Quotient.mkₐ K _).toLinearMap.prod (Ideal.Quotient.mkₐ K _).toLinearMap

theorem endpoints_surjective (x : A) : Function.Surjective (endpoints (K:=K) x) := by
  rintro ⟨a,b⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨(1-x)*a+x*b, Prod.ext ?_ ?_⟩
  · have h : Ideal.Quotient.mk (Ideal.span ({x} : Set A)) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
    change Ideal.Quotient.mk _ ((1-x)*a+x*b) = _
    simp [h]
  · have h : Ideal.Quotient.mk (Ideal.span ({1-x} : Set A)) (1-x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (1-x)))
    have hx : Ideal.Quotient.mk (Ideal.span ({1-x} : Set A)) x = 1 := by
      rw [map_sub,map_one,sub_eq_zero] at h
      exact h.symm
    change Ideal.Quotient.mk _ ((1-x)*a+x*b) = _
    simp [hx]

variable (x : Index 0 1 → A) (d : Index 0 1 → Derivation K A A)

private theorem interval_kernel (a : A) :
    topClass x d a = 0 ↔ includeTop (d (.inr 0)).toLinearMap (endpoints (x (.inr 0))) a = 0 := by
  rw [topClass_eq_zero_iff, includeTop_zero_iff]
  constructor
  · rintro ⟨g,hg,ha⟩
    have h := (relativePrimitive_iff_face_restriction x g).mp hg 0
    exact ⟨g (.inr 0), by simpa [Fintype.sum_sum_type] using ha, Prod.ext h.1 h.2⟩
  · rintro ⟨f,hf,hr⟩
    refine ⟨fun _ => f, (relativePrimitive_iff_face_restriction x _).mpr ?_, ?_⟩
    · intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩
    · simpa [Fintype.sum_sum_type] using hf

/-- The top-degree quotient by derivatives of endpoint-vanishing functions
is the first cohomology of the relative cone for an interval. The equivalence
sends a form to the same form with endpoint component zero. -/
def intervalEquiv :
    Top x d ≃ₗ[K] ConeTop (d (.inr 0)).toLinearMap (endpoints (x (.inr 0))) := by
  let L := includeTop (d (.inr 0)).toLinearMap (endpoints (x (.inr 0)))
  have hker : exactForms x d = LinearMap.ker L := by
    ext a
    change a ∈ exactForms x d ↔ L a = 0
    rw [← Submodule.Quotient.mk_eq_zero]
    exact interval_kernel x d a
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (L.quotKerEquivOfSurjective (includeTop_surjective _ _ (endpoints_surjective _)))

/-- In particular the comparison applies on the actual polar open of the
parameter-dependent affine line, even if a selected endpoint lies outside it. -/
def openIntervalEquiv (B : MvPolynomial (Index 0 1) K) :=
  intervalEquiv (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B))

end Interval
section TorusCube

open BinomialPowerSums.RelativeTopDeRham
variable {t c : ℕ} {A : Type*} [CommRing A] [Algebra K A]

/-- Top-degree coefficients on each facet, in its signed normal convention. -/
abbrev FacetValues (x : Index t c → A) :=
  (j : Fin c) → (A ⧸ Ideal.span ({x (.inr j)} : Set A)) ×
    (A ⧸ Ideal.span ({1-x (.inr j)} : Set A))

/-- Restriction of an ambient form of degree one less than the dimension
to all the facets. On the facet normal to j only its jth coefficient survives. -/
def normalTrace (x : Index t c → A) : (Index t c → A) →ₗ[K] FacetValues x :=
  LinearMap.pi (fun j => (endpoints (x (.inr j))).comp (LinearMap.proj (.inr j)))

theorem normalTrace_surjective (x : Index t c → A) : Function.Surjective (normalTrace (K:=K) x) := by
  intro y
  choose g hg using fun j => endpoints_surjective (K:=K) (x (.inr j)) (y j)
  exact ⟨Sum.elim (fun _ => 0) g, funext hg⟩

theorem normalTrace_zero_iff (x g : Index t c → A) :
    normalTrace (K:=K) x g = 0 ↔ RelativePrimitive x g := by
  rw [relativePrimitive_iff_face_restriction]
  constructor
  · intro h j
    exact ⟨congrArg Prod.fst (congrFun h j), congrArg Prod.snd (congrFun h j)⟩
  · intro h
    exact funext (fun j => Prod.ext (h j).1 (h j).2)

/-- The unrestricted exterior derivative in top degree, in signed coordinates. -/
def topDifferential (d : Index t c → Derivation K A A) : (Index t c → A) →ₗ[K] A :=
  ∑ i, (d i).toLinearMap.comp (LinearMap.proj i)

theorem topDifferential_apply (d : Index t c → Derivation K A A) (g : Index t c → A) :
    topDifferential d g = ∑ i, d i (g i) := by simp [topDifferential, LinearMap.sum_apply]

/-- For any number of torus and interval directions, relative top forms
modulo exact forms identify with the top cokernel of the two-term restriction
diagram. Its coboundaries are the simultaneous derivative and normal trace
of an unrestricted primitive. -/
def topRestrictionEquiv (x : Index t c → A) (d : Index t c → Derivation K A A) :
    Top x d ≃ₗ[K] ConeTop (topDifferential d) (normalTrace x) := by
  let L := includeTop (topDifferential d) (normalTrace x)
  have hker : exactForms x d = LinearMap.ker L := by
    ext a
    change a ∈ exactForms x d ↔ L a = 0
    rw [← Submodule.Quotient.mk_eq_zero]
    change topClass x d a = 0 ↔ includeTop _ _ a = 0
    rw [topClass_eq_zero_iff, includeTop_zero_iff]
    exact exists_congr (fun g => by rw [normalTrace_zero_iff, topDifferential_apply, and_comm])
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (L.quotKerEquivOfSurjective (includeTop_surjective _ _ (normalTrace_surjective x)))

/-- The preceding top comparison for the actual localization at the poles
and at the torus coordinates. -/
def openTopRestrictionEquiv (B : MvPolynomial (Index t c) K) :=
  topRestrictionEquiv (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B))

/-- On the degree below facet top forms, the intrinsic face derivative is
the derivative of any ambient representative followed by facet restriction. -/
def faceExteriorDerivative {G : Type*} [AddCommGroup G] [Module K G]
    (x : Index t c → A) (lower : G →ₗ[K] (Index t c → A)) (I : Submodule K G)
    (hI : I ≤ LinearMap.ker ((normalTrace x).comp lower)) : (G ⧸ I) →ₗ[K] FacetValues x :=
  I.liftQ ((normalTrace x).comp lower) hI

/-- Top comparison including the preceding face differential. Here `G` is
the space of ambient forms two degrees below the top, and `I` consists of
those vanishing on the faces. The hypotheses are exactly preservation of
face vanishing by `lower` and square-zero of the exterior derivative.
The quotient `G ⧸ I` records the face forms that admit ambient extensions. -/
def fullTopRestrictionEquiv {G : Type*} [AddCommGroup G] [Module K G]
    (x : Index t c → A) (d : Index t c → Derivation K A A)
    (lower : G →ₗ[K] (Index t c → A)) (I : Submodule K G)
    (hI : I ≤ LinearMap.ker ((normalTrace x).comp lower))
    (hdd : ∀ w, topDifferential d (lower w) = 0) :
    Top x d ≃ₗ[K] (A × FacetValues x) ⧸ LinearMap.range
      (coneBoundary (topDifferential d) (normalTrace x) (faceExteriorDerivative x lower I hI)) := by
  have heq := range_coneBoundary (topDifferential d) (normalTrace x) lower I.mkQ
    (faceExteriorDerivative x lower I hI) (Submodule.Quotient.mk_surjective _) hdd (fun _ => rfl)
  exact (topRestrictionEquiv x d).trans (Submodule.quotEquivOfEq _ _ heq.symm)

end TorusCube

end
end BinomialPowerSums.RelativeCone
