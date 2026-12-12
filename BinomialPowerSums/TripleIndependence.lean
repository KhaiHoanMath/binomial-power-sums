import BinomialPowerSums.TripleStability
import BinomialPowerSums.TripleInitial
import BinomialPowerSums.TripleBaseStability
import BinomialPowerSums.RelativeQuarticExtend
import BinomialPowerSums.CubicLast

/-! # Simultaneous independence for the two cubic families and the ordinary quartic

The weighted cubic Wronskian has denominator exponent one. Over the
six seed coordinates together with this Wronskian, the ordinary
quartic companion still has an exceptional coefficient of exponent two.
After the relative quartic argument, remove the Wronskian from the list
of generators. What remains is stable under Euler differentiation.
The cubic residue obstruction now supplies the last coordinate.
-/
namespace BinomialPowerSums.QuarticJet.Triple
open SeedTriple PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem independent : AlgebraicIndependent K
    ![F3,laurentD F3,T3,laurentD T3,W3,f,t,j,v,h,jet (ordinaryCompanion 3 1) 0] := by
  obtain ⟨hi,hp⟩ := Assembly.split initial_raw
  have hq := Relative.extend A δ_A hp SeedTriple.g_transcendental
  have hall := Assembly.combine hi hq
  have hw := Assembly.pivot hall
  have hd := Assembly.stable (y := F3) (dy := laurentD F3)
    (z := T3) (dz := laurentD T3) δ_A0
  have hy : LogPair.y ∈ field (Assembly.rest F3 (laurentD F3) T3 (laurentD T3)) := by
    rw [← LogPair.eq_y]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  exact Assembly.finish hall (CubicLast.top hd hy hw)

end
end BinomialPowerSums.QuarticJet.Triple
