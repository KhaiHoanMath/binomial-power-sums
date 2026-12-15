import BinomialPowerSums.SeedMixtureOrder

/-!
# Successive initial blocks in a differential module

If adjoining a vector to a differential subspace increases the
dimension of the generated differential subspace by e, its first e
derivatives suffice, starting with the vector itself. Apply the
cyclic order theorem in the quotient by the earlier subspace.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient ComplexSeed
open scoped Differential
noncomputable section

variable {F V : Type*} [Field F] [Differential F] [AddCommGroup V] [Module F V]
  (D : Connection F V)

omit [Differential F] in
private theorem quotient_rank (S T : Submodule F V) [Module.Finite F ↥(S ⊔ T : Submodule F V)] :
    Module.Finite F (T.map S.mkQ) ∧
    Module.finrank F (T.map S.mkQ) = Module.finrank F ↥(S ⊔ T : Submodule F V) -
      Module.finrank F S := by
  let p : ↥(S ⊔ T : Submodule F V) →ₗ[F] V ⧸ S := S.mkQ.comp (S ⊔ T : Submodule F V).subtype
  have hr : LinearMap.range p = T.map S.mkQ := by
    rw [show p = S.mkQ.comp (S ⊔ T : Submodule F V).subtype from rfl,
      LinearMap.range_comp,Submodule.range_subtype,Submodule.map_sup,
      show S.map S.mkQ = ⊥ from by
        apply eq_bot_iff.mpr
        rintro _ ⟨x,hx,rfl⟩
        rw [Submodule.mem_bot]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx,
      bot_sup_eq]
  have hk : Module.finrank F (LinearMap.ker p) = Module.finrank F S := by
    unfold p
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,← Submodule.range_inclusion _ _ le_sup_left]
    exact LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)
  rw [← hr,← p.finrank_range_add_finrank_ker,hk,Nat.add_sub_cancel]
  exact ⟨inferInstance,rfl⟩

theorem step_span (S : Submodule F V) (hs : D.Stable S) (x : V)
    [Module.Finite F ↥(S ⊔ D.cyclic x : Submodule F V)] :
    S ⊔ D.cyclic x = S ⊔ initialSpan D x
      (Module.finrank F ↥(S ⊔ D.cyclic x : Submodule F V) - Module.finrank F S) := by
  let n := Module.finrank F ↥(S ⊔ D.cyclic x : Submodule F V) - Module.finrank F S
  let Q := D.quotient S hs
  obtain ⟨hf,hr⟩ := quotient_rank S (D.cyclic x)
  rw [cyclic_map D Q _ (D.horizontal_quotient S hs)] at hf hr
  have he : (D.cyclic x).map S.mkQ = (initialSpan D x n).map S.mkQ := by
    rw [cyclic_map D Q _ (D.horizontal_quotient S hs),order_span _ _ (least_order Q (S.mkQ x)),
      hr,initialSpan,initialSpan,Submodule.map_span,← Set.range_comp]
    refine congrArg (fun v : Fin n → V ⧸ S => Submodule.span F (Set.range v)) ?_
    funext i
    exact ((show Function.Semiconj S.mkQ D.deriv Q.deriv from
      D.horizontal_quotient S hs).iterate_right i.val x).symm
  conv_lhs => rw [← Submodule.comap_map_mkQ S (D.cyclic x),he,Submodule.comap_map_mkQ]

variable {ι : Type*}

/-- A finite sum over a prefix-closed family telescopes even if the
chosen order has gaps. -/
theorem prefix_telescope [Fintype ι] (r : Set ι → ℕ) (h0 : r ∅ = 0)
    (hm : Monotone r) (ord : ι → ℕ) (hi : Function.Injective ord) :
    (∑ i, (r {j | ord j ≤ ord i} - r {j | ord j < ord i})) = r Set.univ := by
  classical
  have aux (s : Finset ι) (hd : ∀ i ∈ s, ∀ j, ord j < ord i → j ∈ s) :
      (∑ i ∈ s, (r {j | ord j ≤ ord i} - r {j | ord j < ord i})) = r s := by
    induction s using Finset.induction_on_max_value ord with
    | empty => simp [h0]
    | insert i s his hmax ih =>
      have ht (j : ι) : j ∈ s ↔ ord j < ord i := by
        refine ⟨fun hj => (hmax j hj).lt_of_ne (fun he => his ((hi he) ▸ hj)),?_⟩
        intro hj
        exact (Finset.mem_insert.mp (hd i (Finset.mem_insert_self _ _) j hj)).resolve_left
          (fun e => hj.ne (congrArg ord e))
      have he : (s : Set ι) = {j | ord j < ord i} := Set.ext ht
      have he' : (↑(insert i s) : Set ι) = {j | ord j ≤ ord i} := by
        ext j
        rw [Finset.mem_coe,Finset.mem_insert,ht,Set.mem_ofPred_eq,le_iff_eq_or_lt,hi.eq_iff]
      rw [Finset.sum_insert his,ih (fun a ha b hb => (ht b).mpr (hb.trans ((ht a).mp ha))),
        he,he',Nat.sub_add_cancel (hm (show {j | ord j < ord i} ⊆ {j | ord j ≤ ord i}
          from fun _ h => Nat.le_of_lt h))]
  simpa using aux Finset.univ (by simp)

end
end BinomialPowerSums.SeedMixture
