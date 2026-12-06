# Boundary resolution for the period strata

The main library obtains the period module from the de Rham cohomology of the nonempty open face intersections. This companion package applies embedded resolution to the complement of each of those open schemes. Both packages use Lean 4.33.1 and the same Mathlib revision.

For a dense open immersion into a smooth proper scheme over a field of characteristic zero, the proof takes the vanishing ideal of its complement. Hironaka’s boundary simplification gives a sequence of blowups with regular centers supported over that complement. Its composite is proper and is an isomorphism over the original open. The resolved scheme is smooth and proper, and the reduced inverse image of the complement is a simple normal-crossing Cartier divisor. Applying this result to a compatible face uses the coordinate ring of the face in the period construction. [Geometric application](BoundaryResolution.lean) · [Hironaka’s boundary simplification, pinned source](https://github.com/resolutionorg/hironaka/blob/29f3df958d023a944de44adcca91a18e5dabec88/Hironaka/Resolution/Algebraic/Hir64/ComponentwiseCorollaries.lean)

The boundary components are indexed by their generic points. For any finite nonempty list, the sum of the corresponding reduced ideal sheaves defines a smooth proper intersection. The open immersion on the resolved scheme commutes with the original structure map to the parameter field and has affine inverse images of affine opens. [Intersections](BoundaryStrata.lean) · [The period stratum over its field](BoundaryStrata/PeriodOpen.lean)

Every point of the resolved scheme has an affine étale coordinate chart on which the boundary components through the chosen closed specialization are cut out by distinct coordinates. The other components miss the chart. The differentials of the coordinates give a basis for its actual Kähler differentials. [Local equations and coframes](BoundaryStrata/EtaleCoframe.lean)

If $j$ denotes the immersion of the original affine stratum, Lean computes its de Rham hypercohomology on the proper ambient as $H^q R\Gamma(\bar U,Rj_*\Omega_U^\bullet)$. The theorem constructs the comparison in every integer degree by an injective resolution. For every rational representative of either family the resulting connection belongs to any Serre class containing the scalar connection and these specific cohomologies, with their transported parameter actions. [Derived direct image](BoundaryStrata/PeriodCohomology.lean) · [The two family reductions](BoundaryStrata/PeriodReduction.lean)

For each resolved face, the ordinary direct image also calculates this cohomology. The canonical comparison from the ordinary to the derived direct image is an isomorphism for the complex of universal relative Kähler forms of the original structure morphism. The resulting isomorphism on hypercohomology is defined in every degree. [Ordinary direct images of the open faces](BoundaryStrata/DirectImage.lean)

Run these commands in this directory.

```sh
lake --wfail build BoundaryResolution BoundaryStrata +BoundaryStrata.LogarithmicComplex +BoundaryStrata.DirectImage +BoundaryStrata.EtaleChartApplication
lake env lean -DwarningAsError=true Audit.lean
```

The resolution proves the geometric input for the logarithmic comparison. To deduce Theorem 1.3.1 one must still compute the cohomology of the complement by the logarithmic complex and identify the residue maps with the Gauss–Manin connections.

## Development status of the global comparison

The declaration `ResolvedOpen.logarithmicComparison` attempts to deduce the global quasi-isomorphism from a basis of adapted affine opens. Its proof uses the map between the two rings of sections on each basis member and its intersection with the original open. The affine sheafification unit and the criterion for gluing a quasi-isomorphism on a basis have been checked independently. The assembled declaration and its transport along the two chart-ring isomorphisms still require joint verification.

A proof of geometric origin also requires the horizontal identification of the successive logarithmic quotients with the shifted de Rham complexes of the smooth proper boundary intersections. The chart residue formulas supply the local input for that step. [Candidate global comparison](BoundaryStrata/ResolvedLogComparison.lean) · [Comparison on the rings of a basis open](BoundaryStrata/EtaleChartSheafComparison.lean)
