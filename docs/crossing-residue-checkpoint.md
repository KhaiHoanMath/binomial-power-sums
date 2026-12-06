# Verification of the higher Poincaré residue

The local residue isomorphism sends the weight quotient in degree \(p+q\) to the product of the ordinary Kähler \(q\)-forms on the \(p\)-fold intersections. Here \(p\) is positive. The branch records the proof of its compatibility with the de Rham differential and the normalization on logarithmic generators.

## Kernel-checked results

The degreewise comparison is proved by `CartierCrossing.gradedFaceForms`. Its specialization to flat polynomial-coordinate charts is `CartierCrossing.flatGradedFaceForms`. The signed formula on coefficient lifts is `CrossingResidue.signed_residueCoefficientD`. The equality `CrossingResidue.marked_omit_as_face` identifies each omitted direction in that formula with the surviving wedge on the face. The actual quotient differential on representatives is `CrossingResidue.exteriorGradeD_mk`. The geometric residue coordinates on every representative are given by `CartierCrossing.gradedFaceForms_class`.

[Native build for the flat coordinate comparison](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/47626939528) · [Individual build results for the signed coefficient formula and representatives](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/47628739638/job/146016100161).

The full signed chain identity on the actual affine chart was checked locally with Lean 4.33.1, with warnings treated as errors. `CrossingResidue.faceExteriorD_coordinates` computes the ordinary face differential. `CartierCrossing.gradedFaceForms_d_on_wedge` identifies its signed coordinates with the graded ambient differential. Finally, `CartierCrossing.gradedFaceForms_chain` proves the equality on every class and every face. It assumes an adapted coframe with commuting logarithmic vector fields, injectivity of restriction to the complement, and the coordinate transversality conditions.

## Proofs awaiting final verification

`CartierCrossing.flatGradedFaceForms_universal_chain` expresses the target differential as the universal relative de Rham differential. `CartierCrossing.gradedFaceForms_regular` states that the residue of an ordered logarithmic symbol with arbitrary regular part is the ordinary restriction of that part to its intersection, extended by zero elsewhere. The source files for these results and their supporting lemmas are included for continued checking.

The global geometric-origin assertion for either polynomial family still requires a further comparison on the compactification. The chart calculations alone do not establish that assertion.
