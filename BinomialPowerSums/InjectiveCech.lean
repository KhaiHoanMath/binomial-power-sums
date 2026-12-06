import BinomialPowerSums.AffineCechLifting
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-! # Čech acyclicity of injective vector sheaves

Embed a sheaf in the sheaf of arbitrary, pointwise choices of germs. For an
injective sheaf this embedding splits. On the latter sheaf the ordered Čech
complex contracts pointwise: at each covered point, choose one member of the
cover containing it and insert its index at the start of every tuple.
-/

namespace BinomialPowerSums.AffineCechLifting
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AffineRegular AffineCech
noncomputable section
universe u
variable {K R ι : Type u} [Field K] [CommRing R]
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}}

/-- The presheaf of arbitrary sections of a family of vector spaces. -/
def discontinuousPresheaf (T : X → ModuleCat.{u} K) : X.Presheaf (ModuleCat.{u} K) where
  obj U := ModuleCat.of K ((x : U.unop) → T x)
  map {_ _} f := ModuleCat.ofHom
    { toFun := fun a x => a (f.unop x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The sheaf of discontinuous sections of a family of vector spaces. -/
def discontinuousSheaf (T : X → ModuleCat.{u} K) : X.Sheaf (ModuleCat.{u} K) :=
  ⟨discontinuousPresheaf T,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget (ModuleCat K)) _).mpr
      (TopCat.Presheaf.toTypes_isSheaf X (fun x => T x))⟩

/-- Send each section to the family of its germs. -/
def germEmbedding (F : X.Sheaf (ModuleCat.{u} K)) :
    F ⟶ discontinuousSheaf (fun x => F.presheaf.stalk x) where
  hom :=
    { app := fun U => ModuleCat.ofHom (LinearMap.pi fun x : U.unop => (F.presheaf.germ U.unop x.1 x.2).hom)
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        funext x
        exact F.presheaf.germ_res_apply' f x.1 x.2 s }

instance germEmbedding_mono (F : X.Sheaf (ModuleCat.{u} K)) : Mono (germEmbedding F) where
  right_cancellation := by
    intro G g h e
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply TopCat.Presheaf.section_ext F U.unop
    intro x hx
    exact congrFun (CategoryTheory.congr_fun (congrArg (fun z => z.hom.app U) e) a) ⟨x,hx⟩

variable (T : PrimeSpectrum.Top R → ModuleCat.{u} K) (f : ι → R)
private abbrev G := discontinuousSheaf T

/-- Evaluate a tuple component at a point of its intersection. -/
private def value {m : ℕ} (a : Row (G T) f m) (s : Fin m → ι)
    (x : PrimeSpectrum.Top R) (hx : x ∈ chart f s) : T x := a s ⟨x,hx⟩

private theorem value_congr {m : ℕ} (a : Row (G T) f m) {s s' : Fin m → ι} (e : s = s')
    (x : PrimeSpectrum.Top R) (h : x ∈ chart f s) (h' : x ∈ chart f s') :
    value T f a s x h = value T f a s' x h' := by subst s'; rfl

private theorem value_d {m : ℕ} (a : Row (G T) f m) (s : Fin (m+1) → ι)
    (x : PrimeSpectrum.Top R) (h : x ∈ chart f s) :
    value T f (differential (G T) f a) s x h =
      ∑ i, (-1 : ℤ)^i.val • value T f a (i.removeNth s) x (chart_le_delete f s i h) := by
  let g (i : Fin (m+1)) : (z : chart f s) → T z.1 :=
    fun z => (-1 : ℤ)^i.val • value T f a (i.removeNth s) z.1 (chart_le_delete f s i z.2)
  change (Finset.univ.sum g) ⟨x,h⟩ = _
  rw [Finset.sum_apply]

private theorem chart_entry {m : ℕ} (s : Fin (m+1) → ι) (i : Fin (m+1)) :
    chart f s ≤ PrimeSpectrum.basicOpen (f (s i)) := by
  unfold chart
  rw [← factor f s i, PrimeSpectrum.basicOpen_mul]
  exact inf_le_left

private theorem chart_cons {m : ℕ} (j : ι) (s : Fin m → ι) :
    chart f (Fin.cons (α := fun _ => ι) j s) = PrimeSpectrum.basicOpen (f j) ⊓ chart f s := by
  simp [chart, denominator, Fin.prod_univ_succ, PrimeSpectrum.basicOpen_mul]

private theorem remove_head {m : ℕ} (j : ι) (s : Fin m → ι) :
    (0 : Fin (m+1)).removeNth (Fin.cons (α := fun _ => ι) j s) = s := by
  funext i
  simp [Fin.removeNth]

private theorem remove_tail {m : ℕ} (j : ι) (s : Fin (m+1) → ι) (i : Fin (m+1)) :
    i.succ.removeNth (Fin.cons (α := fun _ => ι) j s) =
      Fin.cons (α := fun _ => ι) j (i.removeNth s) := by
  funext z
  exact Fin.cases (by simp [Fin.removeNth]) (fun k => by simp [Fin.removeNth]) z

private def meetingIndex (x : PrimeSpectrum.Top R)
    (h : ∃ i, x ∈ PrimeSpectrum.basicOpen (f i)) : ι := h.choose

private theorem mem_meetingIndex (x : PrimeSpectrum.Top R)
    (h : ∃ i, x ∈ PrimeSpectrum.basicOpen (f i)) : x ∈ PrimeSpectrum.basicOpen (f (meetingIndex f x h)) :=
  h.choose_spec

private def contract {p : ℕ} (a : Row (G T) f (p+2)) : Row (G T) f (p+1) := fun s x =>
  let hx := show ∃ i, x.1 ∈ PrimeSpectrum.basicOpen (f i) from ⟨s 0, chart_entry f s 0 x.2⟩
  value T f a (Fin.cons (α := fun _ => ι) (meetingIndex f x.1 hx) s) x.1
    (by rw [chart_cons]; exact ⟨mem_meetingIndex f _ hx,x.2⟩)

private theorem contract_cocycle {p : ℕ} (a : Row (G T) f (p+2))
    (ha : differential (G T) f a = 0) :
    differential (G T) f (contract T f a) = a := by
  funext s x
  let hx := show ∃ j, x.1 ∈ PrimeSpectrum.basicOpen (f j) from ⟨s 0, chart_entry f s 0 x.2⟩
  let j := meetingIndex f x.1 hx
  let u := Fin.cons (α := fun _ => ι) j s
  have hu : x.1 ∈ chart f u := by
    rw [show u = Fin.cons (α := fun _ => ι) j s from rfl, chart_cons]
    exact ⟨mem_meetingIndex f _ hx,x.2⟩
  have eqn := value_d T f a u x.1 hu
  rw [ha] at eqn
  have h₀ := value_congr T f a (remove_head j s) x.1 (chart_le_delete f u 0 hu) x.2
  have hi (i : Fin (p+2)) :
      value T f a (i.succ.removeNth u) x.1 (chart_le_delete f u i.succ hu) =
        value T f (contract T f a) (i.removeNth s) x.1 (chart_le_delete f s i x.2) :=
    value_congr T f a (remove_tail j s i) x.1 _ _
  rw [Fin.sum_univ_succ] at eqn
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, hi, Finset.sum_neg_distrib] at eqn
  change (0 : T x.1) = _ at eqn
  rw [h₀] at eqn
  change value T f (differential (G T) f (contract T f a)) s x.1 x.2 = value T f a s x.1 x.2
  rw [value_d]
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using eqn.symm)).symm

/-- The Čech rows of discontinuous sections of any family of fibers
are exact in every positive degree. The contraction inserts an index
chosen pointwise on the covered locus. -/
theorem discontinuous_row_exact (p : ℕ) (a : Row (discontinuousSheaf T) f (p+2))
    (ha : differential _ f a = 0) :
    ∃ b : Row (discontinuousSheaf T) f (p+1), differential _ f b = a :=
  ⟨contract T f a, contract_cocycle T f a ha⟩

/-- Positive Čech cohomology of an injective sheaf of vector spaces vanishes on
every family of distinguished opens, including a standard covering of any
distinguished subopen. Tuple length is one more than Čech degree. -/
theorem injective_row_exact (F : VectorSheaf K R) [Injective F] (p : ℕ)
    (a : Row F f (p+2)) (ha : differential F f a = 0) :
    ∃ b : Row F f (p+1), differential F f b = a := by
  let e := germEmbedding F
  have : Mono e := germEmbedding_mono F
  obtain ⟨r,hr⟩ := Injective.factors (𝟙 F) e
  let a' := mapRow f e a
  have ha' : differential _ f a' = 0 := by
    rw [show a' = mapRow f e a from rfl, ← mapRow_differential, ha]
    funext s
    exact map_zero _
  refine ⟨mapRow f r (contract _ f a'), ?_⟩
  rw [← mapRow_differential, contract_cocycle _ _ _ ha']
  funext s
  exact CategoryTheory.congr_fun (congrArg (fun q => q.hom.app (op (chart f s))) hr) (a s)

end
end BinomialPowerSums.AffineCechLifting
