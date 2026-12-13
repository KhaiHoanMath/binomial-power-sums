import BinomialPowerSums.CoincidentParabolicCoordinates

/-! # Recovering four first companions from the parabolic coordinates -/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries Filter Companions PrimeJet SharedPrime CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private noncomputable def L : ℚ⟦X⟧ →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp liftQ

private theorem L_coe (f : ℚ⟦X⟧) : L f = (liftQ f : LaurentSeries ℂ) := rfl

private theorem L_C (q : ℚ) : L (C q) = q := by
  change (L.comp C) q = q
  exact map_ratCast _ q

theorem inverse_mem (r : ℕ) (M : ℕ → ℕ) (k : ℕ) : inverse r ∈ rationalRing M k := by
  unfold inverse
  apply of_integral
  intro n
  simp only [coeff_map]
  exact ⟨_,rfl⟩

theorem C_mem (q : ℚ) (M : ℕ → ℕ) (k : ℕ) : C q ∈ rationalRing M k := by
  intro d
  filter_upwards [eventually_gt_atTop q.den] with p hp _ _ n _
  by_cases hn : n=0
  · subst n
    rw [coeff_zero_C,den_zero_of_lt hp]
    exact Nat.zero_le _
  · simp [coeff_C,hn,denExponent]

theorem scaling_mem (s : ℕ) (M : ℕ → ℕ) (k : ℕ) : scaling s ∈ rationalRing M k :=
  mul_mem (C_mem _ M k) (mul_mem (inverse_mem 3 M k) (inverse_mem (s+1) M k))


theorem Y_mem (s : ℕ) : Y s ∈ rationalRing id 1 := by
  apply mul_mem (scaling_mem s id 1)
  intro d
  filter_upwards [eventually_gt_atTop 2] with p ho hp hd n hn
  simp only [id] at hd hn ⊢
  unfold allowance
  split
  · exact le_of_eq (W_before 2 s 1 hp (by omega))
  · have h := W_drop 2 s hp ho (by decide : 0 < 1) (show n < 2*p by omega)
    omega

theorem coordinates_mem (i : Fin 3) : ![x,y₀,y₁] i ∈ rationalRing id 1 := by
  fin_cases i
  · exact Y_mem 3
  · exact sub_mem (Y_mem 4) (mul_mem (C_mem 2 id 1) (Y_mem 3))
  · exact sub_mem (Y_mem 5) (mul_mem (C_mem 3 id 1) (Y_mem 3))


private noncomputable def denominator (s : ℕ) : ℚ⟦X⟧ :=
  C (4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s)*(F 2*F s)

private theorem denominator_scaling (s : ℕ) : denominator s*scaling s=1 := by
  have hq : 4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s ≠ 0 := by
    rw [OrdinaryBlocks.alpha_formula,OrdinaryBlocks.alpha_formula]
    positivity
  have hC : C (4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s)*
      C ((4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s)⁻¹) = (1:ℚ⟦X⟧) := by
    rw [← map_mul,mul_inv_cancel₀ hq,map_one]
  calc
    denominator s*scaling s =
        (C (4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s)*
          C ((4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s)⁻¹))*
        (F 2*inverse 3)*(F s*inverse (s+1)) := by unfold denominator scaling; ring
    _ = 1 := by rw [hC,seed_eq 2,seed_eq s,seed_inverse,seed_inverse]; simp

private theorem denominator_Y (s : ℕ) : denominator s*Y s=W 2 s 1 := by
  rw [Y,← mul_assoc,denominator_scaling,one_mul]

private theorem denominator_field (s : ℕ) (hs : 2 ≤ s) : L (denominator s) ∈ field seeds := by
  have hc (q : ℚ) : L (C q) ∈ field seeds :=
    Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ field seeds) (L_C q))
      (SubfieldClass.ratCast_mem (field seeds) q)
  have hf (t : ℕ) (ht : 2 ≤ t) : L (F t) ∈ field seeds :=
    Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ field seeds) (L_coe (F t)))
      (seed_mem (s := t) ht)
  have he : L (denominator s) =
      L (C (4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s))*(L (F 2)*L (F s)) :=
    (map_mul L _ _).trans (congrArg
      (fun z : LaurentSeries ℂ ↦ L (C (4*OrdinaryBlocks.α 2*OrdinaryBlocks.α s))*z)
      (map_mul L (F 2) (F s)))
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ field seeds) he)
    (mul_mem (hc _) (mul_mem (hf 2 (by decide)) (hf s hs)))


private theorem denominator_ne_zero (s : ℕ) : L (denominator s) ≠ 0 := by
  have h : L (denominator s)*L (scaling s)=1 :=
    (map_mul L _ _).symm.trans ((congrArg L (denominator_scaling s)).trans (map_one L))
  exact left_ne_zero_of_mul_eq_one h

private noncomputable def coordinates : Fin 3 → LaurentSeries ℂ := ![L x,L y₀,L y₁]
private noncomputable def source : Option (Fin 3) → LaurentSeries ℂ :=
  fun o ↦ o.elim (L (U 2 1)) coordinates
private noncomputable def original : Option (Fin 3) → LaurentSeries ℂ :=
  fun o ↦ o.elim (L (U 2 1)) ![L (U 3 1),L (U 4 1),L (U 5 1)]
private noncomputable def originalAlgebra := Algebra.adjoin (field seeds) (Set.range original)

private theorem original_U (o : Option (Fin 3)) : original o ∈ originalAlgebra :=
  Algebra.subset_adjoin (Set.mem_range_self o)

private theorem original_F (s : ℕ) (hs : 2 ≤ s) : L (F s) ∈ originalAlgebra := by
  have h : (liftQ (F s) : LaurentSeries ℂ) ∈ originalAlgebra :=
    originalAlgebra.algebraMap_mem (⟨_,seed_mem hs⟩ : field seeds)
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ originalAlgebra) (L_coe (F s))) h


private theorem original_Y (s : ℕ) (hs : 2 ≤ s)
    (hu : L (U s 1) ∈ originalAlgebra) : L (Y s) ∈ originalAlgebra := by
  have hw : L (W 2 s 1) ∈ originalAlgebra := by
    simp only [W,map_sub,map_mul,map_natCast]
    exact sub_mem (mul_mem (natCast_mem originalAlgebra _)
      (mul_mem (original_F 2 (by decide)) hu))
      (mul_mem (natCast_mem originalAlgebra _)
        (mul_mem (original_F s hs) (original_U none)))
  let d : field seeds := ⟨L (denominator s),denominator_field s hs⟩
  have hd : d ≠ 0 := by
    intro h
    exact denominator_ne_zero s (congrArg Subtype.val h)
  have hm : d • L (Y s) ∈ originalAlgebra := by
    change L (denominator s)*L (Y s) ∈ originalAlgebra
    have he : L (denominator s)*L (Y s) = L (W 2 s 1) :=
      (map_mul L _ _).symm.trans (congrArg L (denominator_Y s))
    exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ originalAlgebra) he) hw
  exact (originalAlgebra.toSubmodule.smul_mem_iff hd).mp hm

private theorem original_C (q : ℚ) : L (C q) ∈ originalAlgebra := by
  have hq := originalAlgebra.algebraMap_mem (q : field seeds)
  have he : algebraMap (field seeds) (LaurentSeries ℂ) (q : field seeds) = L (C q) :=
    (map_ratCast _ q).trans (L_C q).symm
  exact Eq.mp (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ originalAlgebra) he) hq


private theorem x_in_original : L x ∈ originalAlgebra :=
  original_Y 3 (by decide) (original_U (some 0))

private theorem y₀_in_original : L y₀ ∈ originalAlgebra := by
  have he : L y₀ = L (Y 4)-L (C 2)*L (Y 3) :=
    (map_sub L (Y 4) (C 2*Y 3)).trans
      (congrArg (fun z : LaurentSeries ℂ ↦ L (Y 4)-z) (map_mul L (C 2) (Y 3)))
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ originalAlgebra) he)
    (sub_mem (original_Y 4 (by decide) (original_U (some 1)))
      (mul_mem (original_C 2) x_in_original))

private theorem y₁_in_original : L y₁ ∈ originalAlgebra := by
  have he : L y₁ = L (Y 5)-L (C 3)*L (Y 3) :=
    (map_sub L (Y 5) (C 3*Y 3)).trans
      (congrArg (fun z : LaurentSeries ℂ ↦ L (Y 5)-z) (map_mul L (C 3) (Y 3)))
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ originalAlgebra) he)
    (sub_mem (original_Y 5 (by decide) (original_U (some 2)))
      (mul_mem (original_C 3) x_in_original))

private theorem option_vec3_property {E : Type*} (P : E → Prop) (a b c d : E)
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (o : Option (Fin 3)) :
    P (o.elim a ![b,c,d]) := by
  cases o with
  | none => exact ha
  | some i =>
    fin_cases i <;> assumption

private theorem source_mem (o : Option (Fin 3)) : source o ∈ originalAlgebra :=
  option_vec3_property (fun z : LaurentSeries ℂ ↦ z ∈ originalAlgebra)
    (L (U 2 1)) (L x) (L y₀) (L y₁)
    (original_U none) x_in_original y₀_in_original y₁_in_original o


private theorem union_supported :
    ∀ w ∈ seeds ∪ Set.range coordinates, Supported id 1 w := by
  rintro w (hw | ⟨i,rfl⟩)
  · exact seeds_uniform _ _ _ hw
  · refine ⟨![x,y₀,y₁] i,coordinates_mem i,?_⟩
    fin_cases i <;> rfl

private theorem original_transcendental :
    Transcendental (Algebra.adjoin (field seeds) (Set.range coordinates)) (L (U 2 1)) := by
  change Transcendental (Algebra.adjoin (field seeds) (Set.range coordinates))
    (liftQ (U 2 1) : LaurentSeries ℂ)
  exact over_adjoin ((U_jump 2 (by decide : 0 < 1)).over_field
    (s := seeds ∪ Set.range coordinates) tendsto_id union_supported)


private theorem L_U (s : ℕ) : L (U s 1) = series (ordinaryCompanion (s+1) 1) := by
  change (liftQ (mk (ordinaryCompanion (s+1) 1)) : LaurentSeries ℂ) = _
  exact lift_mk _

private theorem original_reindexed : original ∘ finSuccEquiv 3 =
    ![series (ordinaryCompanion 3 1),series (ordinaryCompanion 4 1),
      series (ordinaryCompanion 5 1),series (ordinaryCompanion 6 1)] := by
  funext i
  fin_cases i
  · exact L_U 2
  · exact L_U 3
  · exact L_U 4
  · exact L_U 5


/-- The original weight-two row adds the fourth independent element. -/
theorem four_of_coordinates
    (h : AlgebraicIndependent (field seeds)
      ![(liftQ x : LaurentSeries ℂ),(liftQ y₀ : LaurentSeries ℂ),
        (liftQ y₁ : LaurentSeries ℂ)]) :
    AlgebraicIndependent (field seeds)
      ![series (ordinaryCompanion 3 1),series (ordinaryCompanion 4 1),
        series (ordinaryCompanion 5 1),series (ordinaryCompanion 6 1)] := by
  have hv : AlgebraicIndependent (field seeds) coordinates := h
  have hh : AlgebraicIndependent (field seeds) source :=
    (hv.option_iff_transcendental (L (U 2 1))).mpr original_transcendental
  have ho : AlgebraicIndependent (field seeds) original :=
    independent_of_mem_adjoin hh source_mem
  have hf := ho.comp (finSuccEquiv 3) (finSuccEquiv 3).injective
  rwa [original_reindexed] at hf

end
end BinomialPowerSums.Coincident.HarmonicDigits
