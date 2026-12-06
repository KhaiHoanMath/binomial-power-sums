import BinomialPowerSums.PeriodLinearCombinations

/-! # Dévissage of cycles modulo boundaries

For a complex filtered by columns the middle cochain is a pair. The last
column is a subcomplex and projection forgets it. Lifting a boundary under
that projection gives exactness at the middle cohomology group.
-/

namespace BinomialPowerSums.PeriodSubquotient
namespace CycleQuotient

noncomputable section
universe u
variable {K : Type*} [Field K] [Differential K]
variable {A B : Type u} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

abbrev Space (Z N : Submodule K A) := Z ⧸ N.comap Z.subtype

def connection (D : Connection K A) (Z N : Submodule K A)
    (hz : D.Stable Z) (hn : D.Stable N) : Connection K (Space Z N) :=
  (D.restrict Z hz).quotient _ ((D.horizontal_restrict Z hz).comap_stable hn)

def map {Z N : Submodule K A} {Z' N' : Submodule K B} (f : A →ₗ[K] B)
    (hz : ∀ a ∈ Z, f a ∈ Z') (hn : ∀ a ∈ N, f a ∈ N') : Space Z N →ₗ[K] Space Z' N' :=
  (N.comap Z.subtype).mapQ (N'.comap Z'.subtype) ((f.comp Z.subtype).codRestrict Z' fun a => hz a a.2)
    (fun a ha => hn a ha)

theorem map_horizontal {Z N : Submodule K A} {Z' N' : Submodule K B}
    (D : Connection K A) (E : Connection K B) (f : A →ₗ[K] B) (hf : D.Horizontal E f)
    (hz hn hz' hn') (fz fn) :
    (connection D Z N hz hn).Horizontal (connection E Z' N' hz' hn') (map f fz fn) := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg (Submodule.mkQ _ : Z' → Space Z' N') (Subtype.ext (hf a.1))

/-- Shrinking the space of cycles while keeping its ambient boundary
space gives a differential submodule of cohomology. -/
theorem serre_of_le (D : Connection K A) (Z Z' N N' : Submodule K A)
    (hz hz' hn hn') (hZ : Z ≤ Z') (hN : N = N')
    (P : DifferentialProperty K) (hP : SerreClosed P)
    (h : P (connection D Z' N' hz' hn')) : P (connection D Z N hz hn) := by
  subst N'
  let f := map (Z := Z) (N := N) (Z' := Z') (N' := N) (LinearMap.id : A →ₗ[K] A)
    (fun _ h => hZ h) (fun _ h => h)
  have hf : (connection D Z N hz hn).Horizontal (connection D Z' N hz' hn') f :=
    map_horizontal D D _ (fun _ => rfl) _ _ _ _ _ _
  have hf' : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((Submodule.Quotient.mk_eq_zero _ (x := (⟨a.1, hZ a.2⟩ : Z'))).mp hx)
  let e := LinearEquiv.ofInjective f hf'
  apply hP.equiv _ _ e.symm _ (hP.sub _ _ hf.range_stable h)
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have he : ((connection D Z' N hz' hn').restrict _ hf.range_stable).deriv (e x) =
      e ((connection D Z N hz hn).deriv x) := Subtype.ext (hf x).symm
  change e.symm (_) = (connection D Z N hz hn).deriv (e.symm (e x))
  rw [he, e.symm_apply_apply, e.symm_apply_apply]

/-- If a cocycle with zero second component is a cocycle in the first
complex, and every boundary in the second complex lifts, cohomology of
the middle complex lies in the Serre class of the outer two. -/
theorem serre_of_components (D : Connection K A) (E : Connection K B)
    (Z N : Submodule K (A × B)) (ZA NA : Submodule K A) (ZB NB : Submodule K B)
    (nz : N ≤ Z) (hz hn hza hna hzb hnb)
    (zin : ∀ a, (a, (0:B)) ∈ Z ↔ a ∈ ZA) (nin : ∀ a ∈ NA, (a, (0:B)) ∈ N)
    (zout : ∀ a : A × B, a ∈ Z → a.2 ∈ ZB) (nout : N.map (LinearMap.snd K A B) = NB)
    (P : DifferentialProperty K) (hP : SerreClosed P)
    (hA : P (connection D ZA NA hza hna)) (hB : P (connection E ZB NB hzb hnb)) :
    P (connection (D.prod E) Z N hz hn) := by
  let inc := LinearMap.inl K A B
  let pr := LinearMap.snd K A B
  have hi : D.Horizontal (D.prod E) inc := by
    intro a
    exact Prod.ext rfl E.deriv.map_zero.symm
  have hp : (D.prod E).Horizontal E pr := fun _ => rfl
  have pi : ∀ x ∈ N, pr x ∈ NB := fun x hx => nout ▸ ⟨x,hx,rfl⟩
  let i := map (Z := ZA) (N := NA) (Z' := Z) (N' := N) inc (fun a ha => (zin a).2 ha) nin
  let q := map (Z := Z) (N := N) (Z' := ZB) (N' := NB) pr zout pi
  apply hP.of_exact _ _ _ i q
    (map_horizontal D (D.prod E) inc hi _ _ _ _ _ _)
    (map_horizontal (D.prod E) E pr hp _ _ _ _ _ _) _ hA hB
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show (0:B) ∈ NB from NB.zero_mem)
  · intro hx
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hm : z.1.2 ∈ NB := (Submodule.Quotient.mk_eq_zero _
      (x := (⟨pr z.1,zout z.1 z.2⟩ : ZB))).mp hx
    rw [← nout] at hm
    obtain ⟨b,hb,he⟩ := hm
    have hpair : inc (z.1.1-b.1) = z.1-b := Prod.ext rfl (sub_eq_zero.mpr he.symm).symm
    have hz' : inc (z.1.1-b.1) ∈ Z := by rw [hpair]; exact Z.sub_mem z.2 (nz hb)
    have za : z.1.1-b.1 ∈ ZA := (zin _).mp hz'
    refine ⟨Submodule.Quotient.mk (⟨_,za⟩ : ZA), ?_⟩
    apply (Submodule.Quotient.eq' _).mpr
    change -(inc (z.1.1-b.1)) + z.1 ∈ N
    rw [hpair, neg_sub, sub_add_cancel]
    exact hb

end
end CycleQuotient
end BinomialPowerSums.PeriodSubquotient
