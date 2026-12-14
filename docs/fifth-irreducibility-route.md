# A Fuchs-relation proof for the fifth-power differential operator

## Status and scope

The local polynomial identities in this note are formalized in
[`FifthIndicial.lean`](../BinomialPowerSums/FifthIndicial.lean), and the finite
exponent-selection obstruction is checked in
[`FifthFuchsObstruction.lean`](../BinomialPowerSums/FifthFuchsObstruction.lean).
They give a
short classical proof that the actual fifth-power differential operator
has no proper right factor over `ℂ(z)`. The general theorems about
Fuchsian factors and Fuchs' relation used in that proof have **not** been
formalized in this repository. Accordingly, **this note does not claim a
Lean-verified Fuchs-relation proof of irreducibility over `ℂ(z)`**.

A separate formal argument now proves simplicity of the actual minimal
fifth-power differential module over `ℚ(z)`:
[`FifthFrobenius.fifth_simple`](../BinomialPowerSums/FifthSimple.lean).
It uses the complete formal logarithmic solution system, its exact constant
field, the common top variation, and faithful evaluation on the actual seed.
It does not use the unformalized Fuchs-relation bridge discussed here.

The distinction matters for Theorem 12.1. Irreducibility of a linear
differential operator does not, by itself, establish algebraic independence
of four derivatives of one solution. The exact differential order four is
already formalized in
[`FifthSeedOrder.least_complex`](../BinomialPowerSums/FifthSeedOrder.lean);
the general higher-exponent derivative-length assertion remains a
separate problem.

The current formalization also proves simplicity over $\mathbb C(z)$ in
[`FifthComplexModule`](../BinomialPowerSums/FifthComplexModule.lean). The
[new Galois-descent proof](formalization-galois-descent-2026-12-14.md)
identifies the full actual symplectic differential Galois image and proves
unconditional independence of every four consecutive seed derivatives.
Those proofs use formal solutions, differential constant descent, and
symplectic generation; they do not rely on the unformalized general
Fuchs-theory steps in this alternative argument.

## The actual operator and its local data

Write

$$
F_5(z)=\sum_{n\geq0}\left(\sum_{k=0}^{n}\binom nk^5\right)z^n,
\qquad \theta=z\frac{d}{dz}.
$$

The operator used here is

$$
L=\sum_{j=0}^{5}z^jP_j(\theta),
$$

where the six polynomials `P_j` are `FifthLocal.seedRows j`. Its
annihilation of the actual sequence is the checked theorem
`FifthLocal.seed_coefficient_equation` in
[`FifthConifoldSeed.lean`](../BinomialPowerSums/FifthConifoldSeed.lean).
That theorem uses the exact telescoping certificate for the fifth-power
sum, rather than identifying the equation from finitely many samples.

In the ordinary derivative presentation
$L=\sum_{i=0}^{4}a_i(z)(d/dz)^i$, the leading coefficient is

$$
a_4(z)=z^4(4z-7)^2(32z-1)(z^2-11z-1).
$$

Thus every finite singular point is among

$$
0,\quad \frac1{32},\quad
c_- = \frac{11-5\sqrt5}{2},\quad
c_+ = \frac{11+5\sqrt5}{2},\quad \frac74.
$$

The exact normalized indicial polynomials are as follows. Here `s` denotes
the exponent of the local coordinate; at infinity that coordinate is
$t=1/z$, so an exponent `s` means behavior $z^{-s}$.

| Point | Indicial polynomial, including its nonzero scalar | Exponents with multiplicity |
| --- | --- | --- |
| $0$ | $49s^4$ | $0,0,0,0$ |
| $1/32$ | $-\frac{4159375}{2147483648}s(s-1)^2(s-2)$ | $0,1,1,2$ |
| $c$, where $c^2-11c-1=0$ | $c^4(4c-7)^2(32c-1)(2c-11)s(s-1)^2(s-2)$ | $0,1,1,2$ |
| $7/4$ | $-\frac{36315125}{256}s(s-1)(s-3)(s-4)$ | $0,1,3,4$ |
| $\infty$ | $512(s-1)^4$ | $1,1,1,1$ |

The finite identities are `at_zero`, `at_rational_conifold`,
`at_quadratic_conifold`, and `at_double_zero` in the namespace
`FifthLocal.Indicial`. The accompanying theorems
`regular_zero`, `regular_conifold`, and `regular_double_zero` check the
Taylor coefficient vanishing required for the Euler normalizations.
The relevant leading coefficients are proved nonzero by
`rational_conifold_leading_ne_zero`,
`quadratic_conifold_leading_ne_zero`, and
`double_zero_leading_ne_zero`.

At infinity, `infinity_symbol` reverses the actual Euler symbol under
$z=1/t$, $\theta_z=-\theta_t$. Multiplying by $t^5$ gives a
polynomial Euler operator whose constant row is
$P_5(-s)=512(s-1)^4$, as checked by `at_infinity`.
These finite Taylor conditions and the reversed Euler presentation are
the explicit coefficient data for Fuchsian behavior at every point.
The analytic interpretation via Fuchs' criterion is part of the classical
argument below, not a further theorem claimed by these Lean identities.

The point $7/4$ is sometimes described as apparent. The spectrum $0,1,3,4$ alone does not exclude resonant logarithms and
therefore does not prove apparency. **No apparency assertion at $7/4$
is needed in the argument.** Its Fuchsian behavior and exact indicial
polynomial suffice.

## Why the exponents of a right factor are actual subsets

Suppose that a monic version of $L$ factors as
$L=QR$ in $\mathbb C(z)[d/dz]$, with $R$ of order
$k\in\{1,2,3\}$. A factor of a Fuchsian operator is Fuchsian;
see [Chyzak–Goyer–Mezzarobba, Section 2](#references).

At a finite point, set $t=z-c$ and $\theta_t=t\,d/dt$.
For monic Fuchsian factors, write

$$
R=t^{-k}R_0(t,\theta_t),\qquad
Q=t^{-(4-k)}Q_0(t,\theta_t),
$$

with coefficients of $R_0,Q_0$ holomorphic in `t`. Using
$\theta_t t^{-k}=t^{-k}(\theta_t-k)$, the constant Euler row of
$t^4QR$ is

$$
I_Q(s-k)I_R(s).
$$

Consequently $I_R(s)$ divides $I_L(s)$, including
multiplicities. The shift applies to the **left** factor's indicial
polynomial. The right factor's exponents are literal submultisets of the
listed exponents, not merely congruent to them modulo integers. The same
argument applies after changing to $t=1/z$ at infinity and making the
transformed factors monic. This divisibility is also stated explicitly in
[Bostan–Rivoal–Salvy, Section 2.3.3](#references).

The right factor may have extra poles not present in the coefficients of
the monic full operator. Those points cannot be discarded. At any such
finite point, however, every solution of $R$ is a solution of the
ordinary equation $L$. It therefore extends holomorphically across
the point. A Wronskian of independent solutions of $R$ is holomorphic
there and has nonnegative vanishing order. Equivalently, the right
factor's indicial polynomial divides the ordinary-point polynomial
$s(s-1)(s-2)(s-3)$; its distinct nonnegative exponents have sum at
least $k(k-1)/2$. Thus extra apparent singularities can only
increase the obstruction computed below.

## Wronskian orders and the point at infinity

Put $T=k(k-1)/2$, and let $W$ be the nonzero Wronskian, with
respect to $d/dz$, of a basis of solutions of $R$. At a finite
point `a`, Abel's identity and the coefficient of $s^{k-1}$ in the
indicial polynomial give

$$
\operatorname{ord}_a W
=\sum_{i=1}^{k}e_i(a)-T.
$$

At infinity the corresponding formula has the opposite sign in the
correction term:

$$
\operatorname{ord}_{\infty}W
=\sum_{i=1}^{k}e_i(\infty)+T.
$$

Indeed, the change of variable $t=1/z$ multiplies a rank-`k`
Wronskian by
$(dt/dz)^T=(-1)^Tt^{2T}$. Its order in the `t` presentation is
$\sum e_i(\infty)-T$, which gives the displayed formula for the
Wronskian formed with $d/dz$.

For completeness, these orders really define the divisor of a rational
function. Writing
$R=D^k+b_{k-1}(z)D^{k-1}+\cdots+b_0(z)$, Abel's identity gives
$W'/W=-b_{k-1}(z)$. Regular singularity implies that its finite poles
are simple; all their residues are integers by the exponent calculation.
Regularity at infinity gives $b_{k-1}(z)=O(1/z)$, which excludes a
polynomial part. Hence integration yields

$$
W=C\prod_a(z-a)^{n_a},\qquad n_a\in\mathbb Z,\quad C\ne0.
$$

Integer residues alone would not justify rationality without the
condition at infinity: an exponential of a polynomial could otherwise
remain. That possibility is excluded here.

## The finite obstruction table

For a right factor of order `k`, take the `k` smallest exponents in each
of the multisets above. This minimizes its possible Wronskian order at
that point. The three points of spectrum $0,1,1,2$ contribute
separately.

| Right-factor order $k$ | At $0$ | At each of the three points of spectrum $0,1,1,2$ | At $7/4$ | At $\infty$ | Minimum sum over the six points |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 0 | 0 | 1 | **1** |
| 2 | -1 | 0 | 0 | 3 | **2** |
| 3 | -3 | -1 | 1 | 6 | **1** |

The finite certificate `FifthLocal.FuchsObstruction.all_choices` checks
these lower bounds for every selection of the required number of indexed
exponents at the three conifold-type points and the double-zero point.
The origin's exponent sum is always zero. Repeated exponents have
distinct indices, so their multiplicities are preserved.
`no_fuchs_balance` also allows an arbitrary nonnegative integer
contribution from additional points. These theorems verify the finite
obstruction; they do not infer exponent selections or Fuchs' relation
from a differential right factor.

For example, when `k=3`, the least finite exponent sums are `0` at
zero, `2` at each of the three conifold-type points, and `4` at
$7/4$. Subtracting $T=3$ gives `-3`, `-1`, and `1`.
The exponent sum at infinity is `3`, giving order `3+3=6` there.
The total is therefore

$$
-3+3(-1)+1+6=1.
$$

Every other point contributes a nonnegative order. A nonzero rational
function on $\mathbb P^1$ has divisor of degree zero, whereas the
table gives strictly positive degree in each of the three possible
proper orders. This contradiction excludes every proper right factor.
Thus the operator is irreducible over $\mathbb C(z)$ in the
classical sense.

The same calculation can be presented without constructing $W$:
Fuchs' relation for an order-`k` equation is

$$
\sum_{a\in\mathbb P^1}
\left(\sum_{i=1}^{k}e_i(a)-T\right)=-2T.
$$

Ordinary points have zero summand. Additional apparent singularities
have nonnegative summand. Adding `2T` to the infinity summand converts
this formula exactly into the divisor table above.

## What remains to formalize this Fuchs-relation argument

The checked operator and indicial identities supply the concrete input.
A complete formal proof still needs the general bridge from a rational
differential right factor to regular singularity and indicial
divisibility, followed by Fuchs' relation or the equivalent Wronskian
divisor argument. It also needs the connection between absence of proper
right factors and simplicity of the corresponding differential module.
Those general bridges are not assumed as axioms in the checked files.

This argument does not compute the differential Galois group, prove a
global monodromy classification, or establish the four-derivative
algebraic-independence assertion. Those consequences require additional
theorems beyond the irreducibility calculation.

## References

1. Alin Bostan, Tanguy Rivoal, and Bruno Salvy, *Minimization of
   differential equations and algebraic values of E-functions*,
   Mathematics of Computation **93** (2024), 1427–1472,
   [DOI 10.1090/mcom/3912](https://doi.org/10.1090/mcom/3912),
   [author-hosted article](https://mathexp.eu/bostan/publications/BoRiSa24.pdf).
   Section 2.3.3 states Fuchs' relation, positivity at apparent
   singularities, and divisibility of the indicial polynomial of a right
   factor. It describes the resulting obstruction to factors of a given
   order.
2. Frédéric Chyzak, Alexandre Goyer, and Marc Mezzarobba,
   *Symbolic-Numeric Factorization of Differential Operators*,
   ISSAC 2022, [DOI 10.1145/3476446.3535503](https://doi.org/10.1145/3476446.3535503),
   [author-hosted article](https://perso.lip6.fr/Marc.Mezzarobba/papers/ChyzakGoyerMezzarobba_2022.pdf).
   Section 2 records Fuchs' coefficient criterion and closure of
   Fuchsian operators under taking factors.
