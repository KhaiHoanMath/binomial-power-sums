import BinomialPowerSums.DeformedSummation
import BinomialPowerSums.HarmonicCoefficient

/-! # An explicit fifth-power differential recurrence

An exact centered telescoping certificate for the order-four operator
AESZ 22 (https://cydb.mathematik.uni-mainz.de/?format=json&m=lookup&search=true&sol=9826).
The certificate is a polynomial identity checked by `ring`;
no numerical guess or external calculation is used as a proof.
-/

namespace BinomialPowerSums.FifthExplicit
open Polynomial Finset Companions DeformationBridge Telescoping
noncomputable section
set_option maxRecDepth 8000

/-- Coefficients of powers of the series variable, as polynomials in Euler's operator. -/
def thetaCoeff (j : Fin 6) (a : ℚ) : ℚ :=
  ![49*a^4,
    -1085*a^4 - 2002*a^3 - 1638*a^2 - 637*a - 98,
    -16105*a^4 - 68044*a^3 - 102261*a^2 - 66094*a - 15736,
    21000*a^4 + 68712*a^3 + 72568*a^2 + 30072*a + 3808,
    -7440*a^4 - 20256*a^3 - 23024*a^2 - 12896*a - 2944,
    512*(a + 1)^4] j

private def symbol (a : ℚ) (j : ℕ) : ℚ[X] := (X+C (a/2))^5 * (X-C (1/2:ℚ))^j

set_option maxHeartbeats 12000000 in
private theorem certificate (a : ℚ) :
    (49*a^9*(a - 4)^5*(a - 3)^5*(a - 2)^5*(a - 1)^5) • 1 +
    (-7*(a - 4)^5*(a - 3)^5*(a - 2)^5*(a - 1)^5*(155*a^4 - 334*a^3 + 306*a^2 - 139*a + 26)) • falling (a/2) 5 1 +
    (-(a - 4)^5*(a - 3)^5*(a - 2)^5*(16105*a^4 - 60796*a^3 + 80517*a^2 - 41782*a + 5920)) • falling (a/2) 5 2 +
    (8*(a - 4)^5*(a - 3)^5*(2625*a^4 - 22911*a^3 + 73520*a^2 - 102264*a + 51560)) • falling (a/2) 5 3 +
    (-16*(a - 4)^5*(465*a^4 - 6174*a^3 + 30887*a^2 - 68978*a + 58000)) • falling (a/2) 5 4 +
    (512*(a - 4)^4) • falling (a/2) 5 5 =
    (6400*(a - 4)^5) • symbol a 19 +
    (1600*(a - 4)^5*(82*a^2 - 641*a + 1209)) • symbol a 17 +
    (64*(a - 4)^5*(8010*a^4 - 126164*a^3 + 726642*a^2 - 1811463*a + 1648225)) • symbol a 15 +
    (80*(a - 4)^5*(3085*a^6 - 97749*a^5 + 1118024*a^4 - 6265363*a^3 + 18583966*a^2 - 27985388*a + 16815385)) • symbol a 13 +
    (-10*(a - 4)^5*(98715*a^8 - 2249736*a^7 + 21699824*a^6 - 114572946*a^5 + 356824348*a^4 - 654274876*a^3 + 654080836*a^2 - 278821130*a + 6978485)) • symbol a 11 +
    (-5*(a - 4)^5*(337300*a^10 - 10823045*a^9 + 152917595*a^8 - 1255019050*a^7 + 6633147890*a^6 - 23609461700*a^5 + 57356105024*a^4 - 94000937478*a^3 + 99601910906*a^2 - 61729128327*a + 17032450405)/2) • symbol a 9 +
    (5*(a - 4)^5*(220000*a^12 - 4425660*a^11 + 25148194*a^10 + 138111775*a^9 - 3013585735*a^8 + 22065188500*a^7 - 96290488768*a^6 + 279387202898*a^5 - 555257325210*a^4 + 750278009616*a^3 - 660574587034*a^2 + 342175356839*a - 79127271495)/4) • symbol a 7 +
    ((a - 4)^5*(3829375*a^14 - 126447125*a^13 + 1894518350*a^12 - 16983416869*a^11 + 100955272740*a^10 - 415350030480*a^9 + 1189564926537*a^8 - 2277905183706*a^7 + 2443987813039*a^6 + 176015527835*a^5 - 5375672974120*a^4 + 9260188424655*a^3 - 8217459106530*a^2 + 3940125786426*a - 809408362975)/16) • symbol a 5 +
    (-5*(a - 4)^5*(a - 3)^2*(a - 1)^2*(1756375*a^12 - 27740600*a^11 + 118794390*a^10 + 606330204*a^9 - 9467776563*a^8 + 51907785424*a^7 - 166519932972*a^6 + 341390782744*a^5 - 445177728063*a^4 + 336529877128*a^3 - 97181103658*a^2 - 38972141588*a + 27129942875)/256) • symbol a 3 +
    (-5*(a - 4)^5*(a - 3)^4*(a - 1)^4*(2571250*a^10 - 40937075*a^9 + 280304535*a^8 - 1063298536*a^7 + 2356856756*a^6 - 2763863542*a^5 + 525734662*a^4 + 2966258416*a^3 - 3701102782*a^2 + 1458775393*a + 21056635)/1024) • symbol a 1 +
    (5*a^4*(a - 4)^5*(a - 2)^4*(6730625*a^15 - 184022325*a^14 + 2292547035*a^13 - 17120721886*a^12 + 84417166380*a^11 - 282292885760*a^10 + 614147391760*a^9 - 670945751744*a^8 - 538109567296*a^7 + 3573188779648*a^6 - 6624100337152*a^5 + 6071646895104*a^4 - 1352047251456*a^3 - 2795613253632*a^2 + 2717697982464*a - 777450700800)/32768) • X^1 +
    (5*a^2*(a - 4)^5*(a - 2)^2*(52933875*a^17 - 1555121475*a^16 + 20630717990*a^15 - 161220455416*a^14 + 802285227348*a^13 - 2472017636256*a^12 + 3361390359088*a^11 + 7869457925632*a^10 - 56559016814016*a^9 + 158631290542720*a^8 - 263862457340160*a^7 + 247977146506752*a^6 - 47405178093568*a^5 - 199107704266752*a^4 + 277959298646016*a^3 - 174793770270720*a^2 + 53934207270912*a - 6219605606400)/8192) • X^3 +
    ((a - 4)^4*(279776250*a^20 - 8393277375*a^19 + 101027594375*a^18 - 477856954114*a^17 - 2127250098808*a^16 + 50244787659456*a^15 - 404296326708608*a^14 + 2044089631816832*a^13 - 7223663519964288*a^12 + 18215296313622656*a^11 - 31550711622262016*a^10 + 30992882255015936*a^9 + 6016621595457536*a^8 - 80000657711759360*a^7 + 149103944154873856*a^6 - 161010187296784384*a^5 + 111991133031235584*a^4 - 49387939718823936*a^3 + 12647848382300160*a^2 - 1532590426423296*a + 49756844851200)/2048) • X^5 +
    (-5*(a - 4)^4*(44936625*a^18 - 2169855615*a^17 + 46422158576*a^16 - 588108723664*a^15 + 4932114091280*a^14 - 28743720651520*a^13 + 117348914453568*a^12 - 319708263630848*a^11 + 447541700830080*a^10 + 499846352280704*a^9 - 4615848409940480*a^8 + 13499202949769216*a^7 - 24805650433394688*a^6 + 31497350836465664*a^5 - 27955590341148672*a^4 + 16887304044871680*a^3 - 6504635557085184*a^2 + 1397684081000448*a - 120609476444160)/512) • X^7 +
    (-5*(a - 4)^4*(48211775*a^16 - 1642923110*a^15 + 23967848850*a^14 - 182888125580*a^13 + 573849306360*a^12 + 2649937488480*a^11 - 41954410665088*a^10 + 258386586260736*a^9 - 1021917521884928*a^8 + 2864758845728384*a^7 - 5872698733616384*a^6 + 8846353066573824*a^5 - 9667876702317568*a^4 + 7428452469213184*a^3 - 3779894358966272*a^2 + 1131849639903232*a - 148504090312704)/128) • X^9 +
    (5*(a - 4)^4*(2903115*a^14 - 220039551*a^13 + 5869444926*a^12 - 85156083516*a^11 + 788255297188*a^10 - 5030432125536*a^9 + 23072164407104*a^8 - 77729460819360*a^7 + 194013305815680*a^6 - 357976403057600*a^5 + 481714927579648*a^4 - 459448058582528*a^3 + 294238216978944*a^2 - 113416154020864*a + 19837374976000)/16) • X^11 +
    (5*(a - 4)^4*(5311130*a^12 - 199604667*a^11 + 3353338095*a^10 - 33263156834*a^9 + 216626196672*a^8 - 973884095584*a^7 + 3093113250304*a^6 - 6983580418560*a^5 + 11129775511232*a^4 - 12265993214016*a^3 + 8981998257792*a^2 - 4016836327424*a + 857286813696)/4) • X^13 +
    ((a - 4)^4*(4092655*a^10 - 105399197*a^9 + 1084268788*a^8 - 5109271288*a^7 + 3917336632*a^6 + 80341891520*a^5 - 453292408224*a^4 + 1204206586176*a^3 - 1781533465536*a^2 + 1401536481344*a - 453506517760)) • X^15 +
    (-10*(a - 4)^4*(236485*a^8 - 8764875*a^7 + 132045885*a^6 - 1077355630*a^5 + 5257643380*a^4 - 15790588560*a^3 + 28557835040*a^2 - 28436181920*a + 11918302592)) • X^17 +
    (-200*(a - 4)^4*(13941*a^6 - 331989*a^5 + 3226030*a^4 - 16363900*a^3 + 45652692*a^2 - 66323264*a + 39126080)) • X^19 +
    (-160*(a - 4)^4*(4630*a^4 - 72825*a^3 + 422585*a^2 - 1070750*a + 998024)) • X^21 +
    (-3200*(a - 4)^4*(17*a^2 - 135*a + 264)) • X^23 +
    (-512*(a - 4)^4) • X^25 := by
  apply Polynomial.funext
  intro x
  simp [falling, symbol, Finset.prod_range_succ, Polynomial.smul_eq_C_mul]
  ring

set_option maxHeartbeats 6000000 in
/-- All three canonical fifth-power companions obey this exact recurrence. -/
theorem recurrence (i : ℕ) (hi : i < 3) (n : ℕ) :
    thetaCoeff 0 ((n:ℚ)+5) * ordinaryCompanion 5 i (n+5) +
    thetaCoeff 1 ((n:ℚ)+4) * ordinaryCompanion 5 i (n+4) +
    thetaCoeff 2 ((n:ℚ)+3) * ordinaryCompanion 5 i (n+3) +
    thetaCoeff 3 ((n:ℚ)+2) * ordinaryCompanion 5 i (n+2) +
    thetaCoeff 4 ((n:ℚ)+1) * ordinaryCompanion 5 i (n+1) +
    thetaCoeff 5 (n:ℚ) * ordinaryCompanion 5 i n = 0 := by
  let N := n+5
  let L := DeformedRows.row 1 5 (2*i) N
  have hd : Even (2*i) := even_two_mul i
  have hr : 2*i < 5 := by omega
  have hfall (j : ℕ) (hj : j ≤ N) : L (falling ((N:ℚ)/2) 5 j) =
      (N.descFactorial j : ℚ)^5 * ordinaryCompanion 5 i (N-j) := by
    have h := lower_falling 1 5 (2*i) N j (by norm_num) hd hr (by simp) hj
    rw [restore 1 5 (2*i) N (by norm_num) hd (by simp)] at h
    simpa only [L, DeformedRows.row_one, ordinaryCompanion, ordinarySeries] using h
  have hsym (j : ℕ) (hj : Odd j) : L (symbol N j) = 0 := by
    have h := lower_symbol 1 5 (2*i) N j (by norm_num) hd hr (by simp)
      (by simp [hj.neg_one_pow]) (show 0 < N by dsimp [N]; omega)
    rw [restore 1 5 (2*i) N (by norm_num) hd (by simp)] at h
    exact h
  have hodd (j : ℕ) (hj : Odd j) : L (X^j) = 0 :=
    DeformedRows.odd_monomial_zero 1 5 (2*i) N j (by norm_num) (by simp [hj.neg_one_pow]) hd
  have h₁ : L 1 = ordinaryCompanion 5 i N := by
    simp only [L, DeformedRows.row_one, ordinaryCompanion, ordinarySeries]
  have h := congrArg L (certificate N)
  simp only [map_add,map_smul,smul_eq_mul,h₁,
    hfall 1 (by dsimp [N]; omega),
    hfall 2 (by dsimp [N]; omega),
    hfall 3 (by dsimp [N]; omega),
    hfall 4 (by dsimp [N]; omega),
    hfall 5 (by dsimp [N]; omega),
    hsym 19 (by decide), hsym 17 (by decide), hsym 15 (by decide), hsym 13 (by decide), hsym 11 (by decide), hsym 9 (by decide), hsym 7 (by decide), hsym 5 (by decide), hsym 3 (by decide), hsym 1 (by decide),
    hodd 1 (by decide), hodd 3 (by decide), hodd 5 (by decide), hodd 7 (by decide), hodd 9 (by decide), hodd 11 (by decide), hodd 13 (by decide), hodd 15 (by decide), hodd 17 (by decide), hodd 19 (by decide), hodd 21 (by decide), hodd 23 (by decide), hodd 25 (by decide),mul_zero,add_zero] at h
  dsimp [N] at h
  have sub2 : n+5-2 = n+3 := by omega
  have sub3 : n+5-3 = n+2 := by omega
  have sub4 : n+5-4 = n+1 := by omega
  have sub5 : n+5-5 = n := by omega
  simp only [sub2,sub3,sub4,sub5,
    mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h
  apply mul_left_cancel₀ (by positivity : (((n:ℚ)+5)*((n:ℚ)+4)*((n:ℚ)+3)*((n:ℚ)+2)*((n:ℚ)+1))^5 ≠ 0)
  simp only [mul_zero]
  dsimp [thetaCoeff]
  linear_combination h

end
end BinomialPowerSums.FifthExplicit
