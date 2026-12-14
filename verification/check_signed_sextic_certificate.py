#!/usr/bin/env python3
"""Independent exact check of the prescribed-sextuple certificate.

Run with Python 3.10 or later, from any directory. ``--repo PATH`` selects
another checkout. This supplemental check is not part of Lean's trusted
proof. The Lean theorem checks the determinant by sparse Laplace expansion.
Here column multilinearity and the Vandermonde formula instead give

  det(Delta coordinate_j(r+i)) =
    sum_(b_0,...,b_4) prod_j(c_j(b_j-1))
      * prod_(i<j)(b_j-b_i) * prod_j(b_j)^r.

Equality of the resulting tables checks every exponent simultaneously.
The fifth coordinate is also checked symbolically from the binomial and
harmonic quotient recurrence, with rational coefficients and multiplicative
exponential bases. Lean remains the authoritative proof of both identities.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import re

Table = list[tuple[int, int]]
Exponential = dict[int, Fraction]


def require(condition: bool, message: str) -> None:
    """Keep checks active even when Python is invoked with -O."""
    if not condition:
        raise ValueError(message)


def read_table(source: str, name: str) -> Table:
    pattern = (rf"^def {re.escape(name)} : Table :=(.*?)"
               r"(?=^(?:def|theorem|private|end)\b|\Z)")
    match = re.search(pattern, source, re.MULTILINE | re.DOTALL)
    require(match is not None, f"Cannot find concrete table {name}")
    # Long Lean lists may be split into annotated literal chunks joined by ++.
    # Preserve tuple order across every chunk of this one declaration.
    body = re.sub(r"/-.*?-/", "", match.group(1), flags=re.DOTALL)
    body = re.sub(r"--[^\n]*", "", body)
    value = [(int(a), int(c)) for a, c in
             re.findall(r"\((\d+),\s*(-?\d+)\)", body)]
    require(bool(value), f"No literal integer terms found in {name}")
    return value


def quotient_coefficients(exponent: int, degree: int) -> list[Fraction]:
    """Compute the original binomial/harmonic quotient coefficients."""
    quotient: list[Fraction] = []
    for n in range(degree + 1):
        size = 2 * n + 1
        harmonic = [Fraction(0)]
        for k in range(1, size + 1):
            harmonic.append(harmonic[-1] + Fraction(1, k))
        coefficient = sum(((-1) ** (n + k) * comb(size, k) ** exponent
                           * (harmonic[k] - harmonic[size - k])
                           for k in range(size + 1)), Fraction(0))
        for j in range(1, n + 1):
            seed = sum((-1) ** (j + k) * comb(2 * j, k) ** exponent
                       for k in range(2 * j + 1))
            coefficient -= seed * quotient[n - j]
        quotient.append(coefficient)
    return quotient


def symbolic_fifth_quotient() -> Exponential:
    """Derive the fifth coefficient as an exact exponential polynomial."""
    quotient: list[Exponential] = []
    for n in range(6):
        size = 2 * n + 1
        harmonic = [Fraction(0)]
        for k in range(1, size + 1):
            harmonic.append(harmonic[-1] + Fraction(1, k))
        coefficient: defaultdict[int, Fraction] = defaultdict(Fraction)
        for k in range(size + 1):
            coefficient[comb(size, k)] += (
                (-1) ** (n + k) * (harmonic[k] - harmonic[size - k]))
        for j in range(1, n + 1):
            seed: defaultdict[int, Fraction] = defaultdict(Fraction)
            for k in range(2 * j + 1):
                seed[comb(2 * j, k)] += Fraction((-1) ** (j + k))
            for a, c in seed.items():
                for b, d in quotient[n - j].items():
                    coefficient[a * b] -= c * d
        quotient.append({b: c for b, c in coefficient.items() if c != 0})
    return quotient[5]


def verify(repository: Path) -> None:
    modules = repository / "BinomialPowerSums"
    quintic = (modules / "SignedPrescribedQuinticCertificate.lean").read_text()
    sextic = (modules / "SignedPrescribedSexticCertificate.lean").read_text()
    columns = [read_table(quintic, f"coordinate{i}") for i in range(1, 5)]
    columns.append(read_table(sextic, "coordinate5"))
    remainder = read_table(sextic, "remainder")
    leading = re.search(
        r"^def certificate : Table :=\s*\((\d+),\s*(-?\d+)\)::remainder",
        sextic, re.MULTILINE)
    require(leading is not None, "Cannot read certificate's leading term")
    first = (int(leading.group(1)), int(leading.group(2)))
    certificate = [first] + remainder
    normalized = re.sub(r"\s+", "", sextic)
    require("defcoordinates:Fin5→Table:="
            "![QuinticCertificate.coordinate1,QuinticCertificate.coordinate2,"
            "QuinticCertificate.coordinate3,QuinticCertificate.coordinate4,coordinate5]"
            in normalized, "Coordinate selection has changed")
    require("defdeltaMatrix(ij:Fin5):Table:=shifti.val(difference(coordinatesj))"
            in normalized, "Difference-matrix definition has changed")
    require(all(certificate[i][0] > certificate[i + 1][0]
                for i in range(len(certificate) - 1)),
            "Certificate bases are not strictly decreasing")

    actual: defaultdict[int, int] = defaultdict(int)
    selected = 0
    pairs = list(combinations(range(5), 2))
    for terms in product(*columns):
        bases = [b for b, _ in terms]
        if len(set(bases)) != 5:
            continue  # Repeated bases give zero Vandermonde determinant.
        coefficient = prod(c * (b - 1) for b, c in terms)
        vandermonde = prod(bases[j] - bases[i] for i, j in pairs)
        actual[prod(bases)] += coefficient * vandermonde
        selected += 1
    sparse = {b: c for b, c in actual.items() if c != 0}
    require(sparse == dict(certificate), "Symbolic determinant differs from certificate")

    base, coefficient = first
    require(base > 0, "The leading base must be positive")
    require(all(b <= base for b, _ in remainder), "A remainder base is too large")
    require(sum(c * b**3 for b, c in certificate) > 0,
            "The certificate is not positive at exponent three")
    dominance = coefficient * base**4 + sum(min(c, 0) * b**4 for b, c in remainder)
    require(dominance > 0, "Leading-term domination at exponent four fails")
    expected_quotient = {b: -Fraction(c, 13860) for b, c in columns[4]}
    expected_quotient[1] = -Fraction(9767, 13860)
    require(symbolic_fifth_quotient() == expected_quotient,
            "Symbolic fifth quotient coefficient differs from coordinate5")
    for exponent in range(1, 11):
        fifth = quotient_coefficients(exponent, 5)[5]
        coordinate = sum(c * b**exponent for b, c in columns[4])
        require(fifth == -Fraction(coordinate + 9767, 13860),
                f"Fifth quotient coefficient differs at exponent {exponent}")

    print(f"Verified all {len(certificate)} symbolic determinant coefficients.")
    print(f"Vandermonde expansion used {selected} distinct-base tuples.")
    print("Verified positivity at exponent 3 and exact domination from exponent 4.")
    print("Verified coordinate5 symbolically from the original binomial/harmonic recurrence.")
    print("Verified original harmonic quotient coefficients at exponents 1–10.")
    print("These supplemental checks do not replace the Lean kernel proofs.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    verify(parser.parse_args().repo.resolve())


if __name__ == "__main__":
    main()
