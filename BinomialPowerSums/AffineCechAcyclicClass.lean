import BinomialPowerSums.AffineCechLifting

/-! # The class of sheaves acyclic on covers of principal opens

A short exact sequence beginning in this class is exact on sections of each
principal open, so it gives short exact sequences of Čech rows. A cocycle chase
then proves closure under extensions and under cokernels of monomorphisms.
-/

namespace BinomialPowerSums.AffineCechLifting

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open AffineRegular AffineCech
noncomputable section
universe u
variable {K R : Type u} [Field K] [CommRing R]
set_option backward.isDefEq.respectTransparency false

/-- Every positive Čech cocycle on each finite distinguished cover of a
principal open is the coboundary of a cochain on that cover. Tuple length
is one more than the usual Čech degree. -/
def AcyclicOnPrincipalCovers (F : VectorSheaf K R) : Prop :=
  ∀ (b : R) (ι : Type u) [Fintype ι] (f : ι → R),
    (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b →
    ∀ (n : ℕ) (a : Row F f (n+2)), differential F f a = 0 →
      ∃ y : Row F f (n+1), differential F f y = a

/-- Evaluation at a principal open preserves the right epimorphism of each
short exact extension starting in a sheaf acyclic on principal covers. -/
theorem epi_principal_sections_of_acyclic (S : ShortComplex (VectorSheaf K R))
    (hS : S.ShortExact) (h₁ : AcyclicOnPrincipalCovers S.X₁) (b : R) :
    Epi ((sectionFunctor (K := K) (PrimeSpectrum.basicOpen b)).map S.g) := by
  apply epi_sections_at_of_oneCocycles S hS _ (PrimeSpectrum.isCompact_basicOpen b)
  intro ι _ f cover a ha
  exact h₁ b ι f cover 0 a ha

/-- The principal cover criterion gives the required epimorphism on global sections. -/
theorem epi_sections_of_principal_acyclic (S : ShortComplex (VectorSheaf K R))
    (hS : S.ShortExact) (h₁ : AcyclicOnPrincipalCovers S.X₁) :
    Epi ((globalSectionsFunctor K R).map S.g) := by
  apply epi_sections_of_oneCocycles S hS
  intro ι _ f cover a ha
  exact h₁ 1 ι f (by simpa using cover) 0 a ha

private theorem mapRow_surjective {ι : Type u} (f : ι → R)
    (S : ShortComplex (VectorSheaf K R)) (hS : S.ShortExact)
    (h₁ : AcyclicOnPrincipalCovers S.X₁) (p : ℕ) :
    Function.Surjective (mapRow f S.g (p := p)) := by
  intro a
  choose y hy using fun s : Fin p → ι =>
    (ModuleCat.epi_iff_surjective _).mp
      (epi_principal_sections_of_acyclic S hS h₁ (denominator f s)) (a s)
  exact ⟨y,funext hy⟩

/-- Cokernels of monomorphisms between sheaves acyclic on principal covers
are again acyclic on principal covers. -/
theorem acyclicOnPrincipalCovers_of_cokernel (S : ShortComplex (VectorSheaf K R))
    (hS : S.ShortExact) (h₁ : AcyclicOnPrincipalCovers S.X₁) (h₂ : AcyclicOnPrincipalCovers S.X₂) :
    AcyclicOnPrincipalCovers S.X₃ := by
  intro b ι _ f cover n a ha
  let := hS.mono_f
  obtain ⟨y,hy⟩ := mapRow_surjective f S hS h₁ (n+2) a
  have hdy : mapRow f S.g (differential S.X₂ f y) = 0 := by
    rw [mapRow_differential, hy, ha]
  obtain ⟨z,hz⟩ := row_exact_of_left_exact f S hS _ hdy
  have hdz : differential S.X₁ f z = 0 := by
    apply mapRow_injective f S.f _
    rw [mapRow_differential, hz, differential_squared, mapRow_zero]
  obtain ⟨v,hv⟩ := h₁ b ι f cover (n+1) z hdz
  have hfix : differential S.X₂ f (y - mapRow f S.f v) = 0 := by
    rw [diff_sub, ← mapRow_differential, hv, hz, sub_self]
  obtain ⟨w,hw⟩ := h₂ b ι f cover n _ hfix
  exact ⟨mapRow f S.g w, by
    rw [← mapRow_differential, hw, mapRow_sub, mapRow_comp_zero, sub_zero, hy]⟩

/-- The class is closed under extensions. -/
theorem acyclicOnPrincipalCovers_of_extension (S : ShortComplex (VectorSheaf K R))
    (hS : S.ShortExact) (h₁ : AcyclicOnPrincipalCovers S.X₁) (h₃ : AcyclicOnPrincipalCovers S.X₃) :
    AcyclicOnPrincipalCovers S.X₂ := by
  intro b ι _ f cover n a ha
  let := hS.mono_f
  have hc : differential S.X₃ f (mapRow f S.g a) = 0 := by
    rw [← mapRow_differential, ha, mapRow_zero]
  obtain ⟨v,hv⟩ := h₃ b ι f cover n _ hc
  obtain ⟨w,hw⟩ := mapRow_surjective f S hS h₁ (n+1) v
  have hk : mapRow f S.g (a - differential S.X₂ f w) = 0 := by
    rw [mapRow_sub, mapRow_differential, hw, hv, sub_self]
  obtain ⟨z,hz⟩ := row_exact_of_left_exact f S hS _ hk
  have hdz : differential S.X₁ f z = 0 := by
    apply mapRow_injective f S.f _
    rw [mapRow_differential, hz, diff_sub, ha, differential_squared, sub_zero, mapRow_zero]
  obtain ⟨x,hx⟩ := h₁ b ι f cover n z hdz
  exact ⟨mapRow f S.f x+w, by
    rw [diff_add, ← mapRow_differential, hx, hz, sub_add_cancel]⟩

/-- Finite sums of two sheaves in the class stay in the class. -/
theorem acyclicOnPrincipalCovers_biprod {F G : VectorSheaf K R}
    (hF : AcyclicOnPrincipalCovers F) (hG : AcyclicOnPrincipalCovers G) :
    AcyclicOnPrincipalCovers (F ⊞ G) :=
  acyclicOnPrincipalCovers_of_extension _
    (ShortComplex.Splitting.ofHasBinaryBiproduct F G).shortExact hF hG

/-- The principal cover condition is invariant under sheaf isomorphism. -/
theorem acyclicOnPrincipalCovers_of_iso {F G : VectorSheaf K R}
    (e : F ≅ G) (hF : AcyclicOnPrincipalCovers F) : AcyclicOnPrincipalCovers G := by
  intro b ι _ f cover n a ha
  have hc : differential F f (mapRow f e.inv a) = 0 := by
    rw [← mapRow_differential, ha, mapRow_zero]
  obtain ⟨v,hv⟩ := hF b ι f cover n _ hc
  refine ⟨mapRow f e.hom v, ?_⟩
  rw [← mapRow_differential, hv]
  funext s
  exact CategoryTheory.congr_fun ((sectionFunctor (K := K) (chart f s)).mapIso e).inv_hom_id (a s)
end
end BinomialPowerSums.AffineCechLifting
