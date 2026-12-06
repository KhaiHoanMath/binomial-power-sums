# Verification of the higher Poincaré residue

The local residue isomorphism sends the weight quotient in degree \(p+q\) to the product of the ordinary Kähler \(q\)-forms on the \(p\)-fold intersections. Here \(p\) is positive. The branch records the proof of its compatibility with the de Rham differential and the normalization on logarithmic generators.

## Kernel-checked results

The degreewise comparison is proved by `CartierCrossing.gradedFaceForms`. Its specialization to flat polynomial-coordinate charts is `CartierCrossing.flatGradedFaceForms`. The signed formula on coefficient lifts is `CrossingResidue.signed_residueCoefficientD`. The equality `CrossingResidue.marked_omit_as_face` identifies each omitted direction in that formula with the surviving wedge on the face. The actual quotient differential on representatives is `CrossingResidue.exteriorGradeD_mk`. The geometric residue coordinates on every representative are given by `CartierCrossing.gradedFaceForms_class`.

[Native build for the flat coordinate comparison](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/47626939528) · [Individual build results for the signed coefficient formula and representatives](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/47628739638/job/146016100161).

## Proofs awaiting final verification

`CartierCrossing.gradedFaceForms_chain` assembles the coordinate calculations into the signed chain identity for every class. `CartierCrossing.flatGradedFaceForms_universal_chain` expresses the target differential as the universal relative de Rham differential. `CartierCrossing.gradedFaceForms_regular` states that the residue of an ordered logarithmic symbol with arbitrary regular part is the ordinary restriction of that part to its intersection, extended by zero elsewhere. The source files for these results and their supporting lemmas are included for continued checking.

The global geometric-origin assertion for either polynomial family still requires a further comparison on the compactification. The chart calculations alone do not establish that assertion.
