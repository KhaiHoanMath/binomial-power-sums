# Fifth-power differential Galois group and prescribed alternating quintuples

This continuation advances Theorems 1.5 and 12.1 and the simplicity
input to Proposition 11.3. It identifies the full actual fifth-power
differential Galois image and proves an unconditional transcendence
basis of four derivatives. It also raises the exact prescribed
alternating-family theorem from four exponents to five.

The three unrestricted manuscript results remain broader than the
formalization. The precise remaining obligations are listed below.

## 1. The actual fifth-power differential Galois group

Put $K=\mathbb C(z)$, and let $L$ be the generated fundamental solution
field constructed in `FifthSolutionField`. This is the actual field
inside the origin Laurent-logarithm extension. Its definition and
fundamental matrix are unchanged.

The new endpoint
[`FifthSolutionField.differentialGaloisEquiv`](../BinomialPowerSums/FifthFullGalois.lean)
is a group isomorphism

$$
\operatorname{Aut}_{\partial,K}(L)
\simeq \operatorname{Sp}(V,B),\qquad \dim_{\mathbb C}V=4,
$$

where $B$ is the previously certified nondegenerate alternating Gram
form on the actual constant solution coordinates. The codomain is
defined as the full subgroup of complex linear equivalences preserving
that form. Thus the theorem identifies the full symplectic group of
the solution space. It does not depend on a convention for the matrix
of the standard symplectic form.

The corresponding surjectivity statement is
`FifthSolutionField.fullSymplecticImage`. Neither theorem retains an
irreducibility or full-image hypothesis.

### Fixed-field theorem

[`DifferentialGaloisFixedField`](../BinomialPowerSums/DifferentialGaloisFixedField.lean)
proves the required fixed-field theorem in general. Suppose
$C\subseteq K\subseteq S$ have compatible algebra and differential
structures, $C$ is algebraically closed, $K$ has characteristic zero,
$Y'=AY$, and the
fraction field $S$ of $R=K[Y,\det(Y)^{-1}]$ has constant field exactly
$C$. If every differential $K$-automorphism of $S$ fixes $x$, then
$x\in K$.

The proof constructs the horizontal transition matrix in
$S\otimes_K R$. Differential descent and the Nullstellensatz give
constant specializations detecting every nonnilpotent element.
Each specialization induces a differential automorphism of the
generated solution ring and then of its fraction field. Applied to a
fractional representation of $x$, invariance forces
$x\otimes1-1\otimes x$ to be nilpotent. A separate characteristic-zero
tensor descent theorem then puts $x$ in $K$.

The nilpotent step is included explicitly; the proof does not assume
that an arbitrary tensor algebra used along the way is reduced.
[`DifferentialSolutionRingSimple`](../BinomialPowerSums/DifferentialSolutionRingSimple.lean)
also derives differential simplicity of the generated ring. It is not
an additional hypothesis on the actual fifth-power construction.

The concrete specializations are
`FifthSolutionField.fixed_iff_mem_base` and
`FifthSolutionField.origin_solutionRing_simple` in
[`FifthGaloisFixedField`](../BinomialPowerSums/FifthGaloisFixedField.lean).

### Descent, conifold translations, and symplectic generation

The proof of the full image has three further steps.

1. An invariant constant subspace determines an annihilator over the
   solution field. Fixed-field descent brings that annihilator down to
   $K$, and horizontality makes it a differential submodule. The proved
   simplicity of the actual fifth-power connection therefore gives
   irreducibility of its constant representation. The general argument
   is in [`GaloisIrreducibilityDescent`](../BinomialPowerSums/GaloisIrreducibilityDescent.lean).
2. The origin–conifold comparison from the preceding continuation
   transports **every** constant logarithm translation at the conifold
   into an actual automorphism of $L$. In constant coordinates this is
   $I+tN$, with $N\ne0$, $N^2=0$, and $\operatorname{rank}N=1$.
   Preservation of $B$ identifies this family with the entire
   transvection subgroup along a nonzero vector.
3. Irreducibility ensures that some conjugate of that vector is cyclic
   for the regular origin unipotent. Its orbit gives a spanning cubic
   curve of transvection axes. Polynomial avoidance and elementary
   transvection identities supply every axis; the independently proved
   symplectic generation theorem then supplies every isometry of $B$.

The last step uses actual group elements. It does not replace the image
by an unspecified closure, or assume a classification of algebraic
subgroups. The reusable generation results are in
[`SymplecticTransvectionGeneration`](../BinomialPowerSums/SymplecticTransvectionGeneration.lean)
and [`UnipotentCubicAxes`](../BinomialPowerSums/UnipotentCubicAxes.lean).

For classical background on the fixed-field theorem, see Michael F.
Singer, *Introduction to the Galois Theory of Linear Differential
Equations*, [arXiv:0712.4124](https://arxiv.org/abs/0712.4124),
Theorem 1.3.9 and Corollary 1.3.10. For an elementary account of
symplectic generation by transvections, see Yaim Cooper,
[*Generators of the Symplectic Group*](https://math.mit.edu/~dav/sympgen.pdf)
(2005). The results needed here have Lean proofs; these references are
background, not imported assumptions.

## 2. Complete derivative bases for the fifth-power seed

Write

$$
f_5(z)=\sum_{n\ge0}\left(\sum_{k=0}^{n}\binom nk^5\right)z^n,
\qquad D_5=K\bigl(f_5^{(n)}:n\ge0\bigr).
$$

[`FifthDerivativeTranscendenceBasis`](../BinomialPowerSums/FifthDerivativeTranscendenceBasis.lean)
proves, for every $k\ge0$, that

$$
f_5^{(k)},\quad f_5^{(k+1)},\quad
f_5^{(k+2)},\quad f_5^{(k+3)}
$$

are algebraically independent over $K$ and generate $D_5$. Consequently
they form a transcendence basis and

$$
\operatorname{trdeg}_K D_5=4,
\qquad D_5\simeq_K K(X_0,X_1,X_2,X_3).
$$

The exact entry points are `four_consecutive_algebraicIndependent`,
`shiftedJets_transcendenceBasis`, `derivativeField_trdeg`, and
`derivativeFieldRationalEquiv`, all in `FifthComplex`.
`FifthSolutionField.four_seed_jets` supplies the initial quartet.

These assertions concern the field of derivatives of **one seed** over
$\mathbb C(z)$. They do not compute its successive relative
transcendence degree after adjoining all derivative fields of other
exponents. Nor is $D_5$ identified with the full fundamental solution
field: a single solution's derivative field and the field of a complete
fundamental system are different constructions.

### A shifted quartet with all other seed labels

[`FifthDerivativeMixed`](../BinomialPowerSums/FifthDerivativeMixed.lean)
retains any one shifted quartet jointly with one arbitrarily chosen
derivative of every other ordinary and alternating seed. Any family
independent over the field of all seed derivatives can also be adjoined.
In particular, `LastCompanions.with_fifth_quartet_and_all_other_jets`
retains every last positive companion in both signs. This is one
algebraically independent family over $\mathbb C(z)$, indexed by all
those labels. It selects one quartet at a time; it does not assert
simultaneous independence of all fifth-power derivatives.

## 3. Five arbitrary prescribed alternating exponents

Let $E$ be the field generated over $\mathbb C(z)$ by every derivative
of every seed, for both signs and every exponent $r\ge3$. Fix

$$
4\le r_0<r_1<r_2<r_3<r_4,
\qquad 0<j<\lfloor r_0/2\rfloor.
$$

[`Coincident.SignedPrescribed.actual_quintuple_companions`](../BinomialPowerSums/SignedPrescribedQuintic.lean)
proves algebraic independence over $E$ of the five alternating
companion generating series at $(r_i,j)$. The exponents are prescribed
arbitrarily in this range. No asymptotic cutoff is imposed.

The proof expands the required consecutive determinant into an exact
integer exponential polynomial. Its certificate contains 265 terms.
The smallest exponent is checked directly, and a leading-term bound
proves positivity at every larger exponent. Discrete determinant
identities then pass from consecutive exponents to arbitrary gaps.
The certificate is checked by Lean reduction and proved arithmetic
identities, not a floating-point computation or an external assertion.

[`SignedPrescribedQuinticMixed`](../BinomialPowerSums/SignedPrescribedQuinticMixed.lean)
retains the five alternating companions jointly with every ordinary
companion at an admissible fixed positive base index and a prescribed
ordinary pair at every higher index. The alternating index and the
ordinary base index can be chosen independently. The mixed result is
over $E$. Separately, `actual_quintuple_with_seeds` retains the five
alternating companions with every seed value over $K$.

### Five fixed initial exponents and an arbitrary finite tail

[`SignedPrescribedQuinticExtension`](../BinomialPowerSums/SignedPrescribedQuinticExtension.lean)
proves a stronger extension statement. Fix the entire quintuple above
and any $n\ge0$. There is one cutoff $N$, depending on that quintuple,
$j$, and $n$, such that **every** choice

$$
N\le t_0<t_1<\cdots<t_{n-1}
$$

can be adjoined at the same index $j$, preserving independence of all
$5+n$ companions over $E$. The five fixed exponents need not lie above
the cutoff. The cutoff does not depend on the gaps or the selected tail,
and the theorem does not provide a numerical formula for it.

The abstract input,
[`DiscreteChebyshev.uniform_extension`](../BinomialPowerSums/DiscreteChebyshevExtension.lean),
uses a Schur complement to retain a fixed invertible initial block while
applying the uniform determinant theorem to the tail.

## 4. Simplicity and the cohomological degree problem

[`QuarticComplexModule`](../BinomialPowerSums/QuarticComplexModule.lean)
proves simplicity of the actual ordinary quartic derivative module over
$\mathbb C(z)$, not only the earlier $\mathbb Q(z)$ statement. It proves
that the derivative span has rank three and that every nonzero element
of that span generates the entire span over $\mathbb C(z)$ by its
iterated derivatives.

The reusable theorem `Connection.simple_of_full_variation_chain` is a
simplicity criterion in arbitrary finite rank. For a nonzero
$K$-differential module $V$, take an extension field $L$ whose constants
lie in the image of a specified field $C$, and a $K$-automorphism
$\sigma$ of $L$ fixing $C$. On $\operatorname{Hom}_K(V,L)$ put
$N(f)=\sigma\circ f-f$. The criterion requires the horizontal
functionals

$$
u,\ Nu,\ \ldots,\ N^q u
$$

to form an $L$-basis of the full space
$\operatorname{Hom}_K(V,L)$, requires $N^{q+1}u=0$, and requires the
last functional $N^q u:V\to L$ to be injective. These hypotheses imply
simplicity. The actual quartic specialization proves each hypothesis,
including the constant-field statement and the injectivity of the
final evaluation map. The general criterion does not itself establish
these hypotheses for every higher-exponent seed.

For the fifth-power origin action,
[`FifthOriginIndecomposable`](../BinomialPowerSums/FifthOriginIndecomposable.lean)
also proves that every positive power retains a full length-four
unipotent chain. Such an action cannot permute a nontrivial finite
collection of pairwise disjoint nonzero subspaces.

The existing geometry theorems provide smooth projective realizations
of the actual rational seed modules over $\mathbb Q(z)$ in **some**
cohomological degree $m$ satisfying

$$
F_4:\ 1\le m\le2,\qquad F_5:\ 1\le m\le3.
$$

These are existential realization bounds. They do not assert that
every possible realization has degree in the displayed interval, and
the new simplicity results do not exclude all lower smooth degrees.
Degree one remains to be excluded for $F_4$; degrees one and two remain
to be excluded for $F_5$. The desired sharp degree is $r-2$.

The remaining comparison must apply a local monodromy bound to an
arbitrary smooth realization and its differential subquotients. Katz's
[*Nilpotent connections and the monodromy theorem*](https://www.numdam.org/item/PMIHES_1970__39__175_0.pdf)
(1970), Theorem 14.3, states the open smooth version with exponent at
most the number of nonzero logarithmic Hodge terms, hence at most
$m+1$ in degree $m$. That general geometric-to-local-monodromy bridge
is not proved in this repository. No new theorem assumes it and then
labels the sharp degree as unconditional.

## 5. Remaining scope

| Main result | Remaining formalization |
| --- | --- |
| Theorem 1.5 | Arbitrary prescribed simultaneous collections across both signs, all exponents, and every intermediate companion index. At one alternating index, arbitrary prescribed small-exponent families of size at least six remain outside the exact theorem; fixed five-exponent families with arbitrary finite tails above a uniform cutoff are covered. |
| Theorem 12.1 | Complete derivative bases and exact successive relative transcendence degrees for all exponents. The fifth-power full differential Galois image and the unconditional single-seed four-derivative basis are supplied here. |
| Proposition 11.3 | General seed simplicity and exclusion of all lower smooth cohomological degrees. Degree one remains to be excluded for $F_4$; degrees one and two remain to be excluded for $F_5$. Absolute projectivity was supplied in the preceding continuation. |

## 6. Verification

This continuation adds **33 core proof modules**, comprising 5,193 lines
of Lean source. The checks below passed on the exact Lean sources
published in this continuation.

| Verification | Result |
| --- | --- |
| Aggregate import coverage | All **1,188** core proof files imported |
| Full build with warnings treated as errors | Passed |
| Manuscript theorem index and examples | Passed |
| Full core dependency audit | **27,382** serialized entries in **1,189** project modules, including the aggregate module |
| Continuation kernel replay | **5,618** declaration types and **5,600** bodies in **224** cumulative continuation modules |
| Companion geometry build and audit | Passed |

All new proof files are imported by the root library and listed in
[`verification/ContinuationAudit.lean`](../verification/ContinuationAudit.lean).
The audit independently checks every serialized declaration type and
available body, including private and generated entries. It compares
each body's inferred type with the serialized type, rejects axioms,
unsafe declarations, and partial declarations in these modules, and
restricts dependencies to `propext`, `Classical.choice`, and `Quot.sound`.

The publication workflows are the [core verification](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49219141832)
and [geometry verification](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49219141852).
The same Lean sources passed the full checks before publication in
[core run 49218151465](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49218151465)
and [geometry run 49218151456](https://github.com/KhaiHoanMath/binomial-power-sums/actions/runs/49218151456).

Reproduce the checks with the pinned toolchain and dependencies:

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true verification/MainResults.lean
lake env lean -DwarningAsError=true verification/Audit.lean
lake env lean -DwarningAsError=true verification/ContinuationAudit.lean
```

The companion geometry build and its audits are described in
[`geometry/README.md`](../geometry/README.md). The published proof
revision is pinned in [`CITATION.cff`](../CITATION.cff).
