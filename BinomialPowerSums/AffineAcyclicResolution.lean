import BinomialPowerSums.AffineDimensionShift
import BinomialPowerSums.AffineHypercohomologyOne

/-! # Computing hypercohomology with a class of acyclic sheaves

A bounded-below exact complex whose terms belong to a class closed under
cokernels of monomorphisms has its cycles in the same class. If sections
lift in extensions by those cycles, the complex of sections is exact.
Applied to the cone of an injective resolution, this proves invertibility
of the canonical derived-sections comparison.
-/

namespace BinomialPowerSums.AffineRegular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex AffineCechLifting

noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type*} [Category* D] [Abelian D]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

/-- Closure and exactness properties of a class adapted to a left exact functor.
The cokernel condition applies to monomorphisms between two objects of the class. -/
structure AdaptedClass (L : C ⥤ D) (P : C → Prop) : Prop where
  ofIso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y
  injectives : ∀ X : C, Injective X → P X
  biprod : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)
  cokernel : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃
  epi : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → Epi (L.map S.g)

private theorem exact_cone_of_quasiIso {V W : CochainComplex C ℤ}
    (f : V ⟶ W) (hf : QuasiIso f) (n : ℤ) : (mappingCone f).ExactAt n := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have hq : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso C f).mpr hf
  have hz : IsZero T.obj₃ := Triangle.isZero₃_of_isIso₁ T ht hq
  rw [exactAt_iff_isZero_homology]
  exact IsZero.of_iso ((DerivedCategory.homologyFunctor C n).map_isZero hz)
    ((DerivedCategory.homologyFunctorFactors C n).app _).symm

private theorem quasiIso_of_exact_cone {V W : CochainComplex D ℤ} (f : V ⟶ W)
    (h : ∀ q : ℤ, (mappingCone f).ExactAt q) : QuasiIso f := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have hz (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor D n).obj T.obj₃) :=
    IsZero.of_iso ((exactAt_iff_isZero_homology _ _).mp (h n))
      ((DerivedCategory.homologyFunctorFactors D n).app _)
  refine ⟨fun n ↦ ?_⟩
  have : Epi ((DerivedCategory.homologyFunctor D n).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T ht n).mpr ((hz n).eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor D n).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T ht (n-1) n (by omega)).mpr
      ((hz (n-1)).eq_of_src _ _)
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors D n) f).mp
    (isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D n).map T.mor₁))

/-- Applying the functor preserves exactness in every degree of a bounded-below
acyclic complex of adapted objects. -/
theorem AdaptedClass.exact_map {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L]
    {P : C → Prop} (h : AdaptedClass L P) (E : CochainComplex C ℤ)
    (bound : ℤ) (hbound : ∀ i < bound, IsZero (E.X i))
    (he : ∀ i, E.ExactAt i) (hp : ∀ i, P (E.X i)) :
    ∀ i, ((L.mapHomologicalComplex _).obj E).ExactAt i := by
  let Q (j : ℤ) := ShortComplex.mk _ _ (E.d_comp_d j (j+1) ((j+1)+1))
  have hex (j : ℤ) : (Q j).Exact :=
    (exactAt_iff' E j (j+1) ((j+1)+1) ((ComplexShape.up ℤ).prev_eq' rfl)
      ((ComplexShape.up ℤ).next_eq' rfl)).mp (he _)
  let S (j : ℤ) := ShortComplex.mk _ _ (cycle_zero (Q (j+1)) (Q j).iCycles (Q j).iCycles_g)
  have hs (j : ℤ) : (S j).ShortExact := cycle_extension (Q (j+1)) (hex _) (Q j).iCycles (Q j).iCycles_g
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (Q j).iCycles (Q j).g (Q j).iCycles_g) (Q j).cyclesIsKernel)
  have hz (j : ℤ) (hj : j+1 < bound) : P (Q j).cycles := by
    exact h.injectives _ (IsZero.of_mono (Q j).iCycles (hbound _ hj)).injective
  have H (n : ℕ) : P (Q ((bound-2) + (n:ℤ))).cycles := by
    induction n with
    | zero => apply hz; omega
    | succ n ih =>
      have hh := h.cokernel (S ((bound-2) + (n:ℤ))) (hs _) ih (hp _)
      rw [Nat.cast_succ, ← add_assoc]
      exact hh
  have hc (j : ℤ) : P (Q j).cycles := by
    by_cases hj : j+1 < bound
    · exact hz j hj
    · have ee : bound-2 + ((j-(bound-2)).toNat:ℤ) = j := by omega
      simpa only [ee] using H (j-(bound-2)).toNat
  intro i
  let j := i-2
  have hh : ((L.mapHomologicalComplex _).obj E).ExactAt ((j+1)+1) := by
    apply (exactAt_iff' _ (j+1) ((j+1)+1) (((j+1)+1)+1)
      ((ComplexShape.up ℤ).prev_eq' rfl) ((ComplexShape.up ℤ).next_eq' rfl)).mpr
    exact exact_map_of_epi_cycles L (Q (j+1)) (h.epi (S j) (hs j) (hc j))
  convert hh using 1
  dsimp [j]
  omega

/-- A quasi-isomorphism of nonnegative complexes of adapted objects is a
quasi-isomorphism after applying the left exact functor. -/
theorem AdaptedClass.quasiIso_map {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L]
    {P : C → Prop} (h : AdaptedClass L P) {V W : CochainComplex C ℤ}
    [V.IsStrictlyGE 0] [W.IsStrictlyGE 0] (f : V ⟶ W) (hf : QuasiIso f)
    (hv : ∀ i, P (V.X i)) (hw : ∀ i, P (W.X i)) :
    QuasiIso ((L.mapHomologicalComplex _).map f) := by
  have hb (i : ℤ) (hi : i < -1) : IsZero ((mappingCone f).X i) :=
    (mappingCone.isZero_X_iff f i).mpr ⟨V.isZero_of_isStrictlyGE 0 _ (by omega),
      W.isZero_of_isStrictlyGE 0 _ (by omega)⟩
  have hh := h.exact_map (mappingCone f) (-1) hb (exact_cone_of_quasiIso f hf)
    (fun i ↦ h.ofIso (homotopyCofiber.XIsoBiprod f i (i+1) rfl).symm
      (h.biprod (hv _) (hw _)))
  apply quasiIso_of_exact_cone
  intro i
  apply (exactAt_iff_isZero_homology _ _).mpr
  exact IsZero.of_iso ((exactAt_iff_isZero_homology _ _).mp (hh i))
    (((homologyFunctor _ _ i).mapIso (mappingCone.mapHomologicalComplexIso f L)).symm)

variable {K A : Type u} [Field K] [CommRing A]

private instance derivedGamma_preservesLimits : PreservesLimits (globalSectionsFunctor K A) :=
  inferInstanceAs (PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
    (evaluation _ _).obj (Opposite.op ⊤)))

/-- A nonnegative complex of adapted sheaves computes its total derived
global sections by its ordinary sections. -/
theorem isIso_derivedSectionsComparison_of_adapted
    {P : VectorSheaf K A → Prop} (h : AdaptedClass (globalSectionsFunctor K A) P)
    (F : CochainComplex (VectorSheaf K A) ℕ) (hF : ∀ n, P (F.X n)) :
    IsIso (derivedSectionsComparison F) := by
  obtain ⟨I,hI,i,hi⟩ := exists_injectiveResolution F
  let Γ := globalSectionsFunctor K A
  let W := ((InjectiveObject.ι _).mapCochainComplexPlus.obj I).obj
  let V := (boundedSheafComplex F).obj
  have : W.IsStrictlyGE 0 := by
    change IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have hv (q : ℤ) : P (V.X q) := by
    cases q with
    | ofNat n =>
      exact h.ofIso (F.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).symm (hF _)
    | negSucc n =>
      have hn := V.isZero_of_isStrictlyGE 0 (Int.negSucc n) (by omega)
      exact h.injectives _ hn.injective
  have hw (q : ℤ) : P (W.X q) := h.injectives _ (I.obj.X q).2
  have h' := h.quasiIso_map (V := V) (W := W) i.hom hi hv hw
  apply (isIso_comparison_iff_resolution F I i hi).mpr
  apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff ((Γ.mapHomologicalComplex _).map i.hom)).mpr h'

open RelativeTopDeRham RelativeFormFaces
/-- The coordinate-to-hypercohomology map in every degree, with the
acyclic class attached to the actual relative differential-form sheaves. -/
theorem isIso_chartCohomologyComparison_of_adapted {t c d : ℕ}
    (B : MvPolynomial (Index t c) K) (e : Index t c ≃ Fin d)
    {P : VectorSheaf K (OpenRing B) → Prop}
    (h : AdaptedClass (globalSectionsFunctor K (OpenRing B)) P)
    (hF : ∀ n, P ((chartSheafComplex B e).X n)) (q : ℕ) :
    IsIso (chartCohomologyComparison B e q) := by
  have := isIso_derivedSectionsComparison_of_adapted h (chartSheafComplex B e) hF
  have : IsIso (comparisonOnCohomology (chartSheafComplex B e) (q:ℤ)) := by
    dsimp only [comparisonOnCohomology]
    infer_instance
  dsimp only [chartCohomologyComparison]
  infer_instance

/-- The comparison from the divergence quotient of the paper is invertible
on the same hypotheses. -/
theorem isIso_openTopComparison_of_adapted {t c n : ℕ} (B : MvPolynomial (Index t c) K)
    (e : Index t c ≃ Fin (n+1)) {P : VectorSheaf K (OpenRing B) → Prop}
    (h : AdaptedClass (globalSectionsFunctor K (OpenRing B)) P)
    (hF : ∀ q, P ((chartSheafComplex B e).X q)) :
    IsIso (openTopComparison B e) := by
  have := isIso_chartCohomologyComparison_of_adapted B e h hF (n+1)
  dsimp only [openTopComparison]
  infer_instance

end
end BinomialPowerSums.AffineRegular
