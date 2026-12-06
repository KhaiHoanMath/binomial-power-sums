# Boundary resolution for the period strata

The main library obtains the period module from the de Rham cohomology of the nonempty open face intersections. This companion package applies embedded resolution to the complement of each of those open schemes. Both packages use Lean 4.33.1 and the same Mathlib revision.

For a dense open immersion into a smooth proper scheme over a field of characteristic zero, the proof takes the vanishing ideal of its complement. Hironaka’s boundary simplification gives a sequence of blowups with regular centers supported over that complement. Its composite is proper and is an isomorphism over the original open. The resolved scheme is smooth and proper, and the reduced inverse image of the complement is a simple normal-crossing Cartier divisor. Applying this result to a compatible face uses the coordinate ring of the face in the period construction. [Geometric application](BoundaryResolution.lean) · [Hironaka’s boundary simplification, pinned source](https://github.com/resolutionorg/hironaka/blob/29f3df958d023a944de44adcca91a18e5dabec88/Hironaka/Resolution/Algebraic/Hir64/ComponentwiseCorollaries.lean)

The boundary components are indexed by their generic points. For any finite nonempty list, the sum of the corresponding reduced ideal sheaves defines a smooth proper intersection. The open immersion on the resolved scheme commutes with the original structure map to the parameter field and has affine inverse images of affine opens. [Intersections](BoundaryStrata.lean) · [The period stratum over its field](BoundaryStrata/PeriodOpen.lean)

Run these commands in this directory.

```sh
lake --wfail build BoundaryResolution BoundaryStrata +BoundaryStrata.PeriodOpen
lake env lean -DwarningAsError=true Audit.lean
```

The resolution proves the geometric input for the logarithmic comparison. To deduce Theorem 1.3.1 one must still compute the cohomology of the complement by the logarithmic complex and identify the residue maps with the Gauss–Manin connections.
