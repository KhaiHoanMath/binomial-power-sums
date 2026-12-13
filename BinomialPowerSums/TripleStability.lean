import BinomialPowerSums.TripleAssembly

/-! # Differential stability after removing the cubic primitive -/
namespace BinomialPowerSums.QuarticJet.Assembly
open PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem stable {y dy z dz : L}
    (hδ : ∀ q ∈ ({y,dy,z,dz} : Set L), δ q ∈ field {y,dy,z,dz}) :
    ∀ q ∈ rest y dy z dz, δ q ∈ field (rest y dy z dz) := by
  let E := field (rest y dy z dz)
  have hr : rest y dy z dz = ({y,dy,z,dz} : Set L) ∪ {f,t,j,v,h} := by
    ext q
    simp only [rest,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
  have hm (q : L) (hq : q ∈ ({f,t,j,v,h} : Set L)) : q ∈ E :=
    IntermediateField.subset_adjoin _ _ (hr.symm ▸ Set.mem_union_right _ hq)
  have hf := hm f (by simp)
  have ht := hm t (by simp)
  have hj := hm j (by simp)
  have hv := hm v (by simp)
  have hp : p ∈ E := by rw [← inc_p]; exact E.algebraMap_mem _
  have ha : a ∈ E := by rw [← inc_a]; exact E.algebraMap_mem _
  have hb : b ∈ E := by rw [← inc_b]; exact E.algebraMap_mem _
  intro q hq
  change δ q ∈ E
  rw [hr] at hq
  rcases hq with hq|hq
  · have hab : field {y,dy,z,dz} ≤ E := IntermediateField.adjoin.mono _ _ _
      (show ({y,dy,z,dz} : Set L) ⊆ rest y dy z dz by rw [hr]; exact Set.subset_union_left)
    exact hab (hδ q hq)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · rw [δ_f]
    exact mul_mem ht hf
  · rw [δ_t]
    exact E.sub_mem (E.sub_mem hb (mul_mem ha ht)) (E.div_mem (pow_mem ht 2) (ofNat_mem E 2))
  · obtain ⟨c,hc⟩ := δ_j
    rw [hc]
    exact mul_mem (E.algebraMap_mem c) hf
  · rw [δ_v]
    exact E.sub_mem (E.div_mem hj (mul_mem hp hf)) (mul_mem ha hv)
  · rw [δ_h]
    exact E.div_mem hv hf

end
end BinomialPowerSums.QuarticJet.Assembly
