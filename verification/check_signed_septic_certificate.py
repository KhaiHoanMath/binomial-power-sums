#!/usr/bin/env python3
"""Independently check the exact seven-exponent certificate.

Run with Python 3.10 or later, from any directory. ``--repo PATH`` selects
another checkout. Only the standard library is required.

Lean checks its determinant by a collection of sparse Laplace expansions.
This verifier instead uses column multilinearity and the Vandermonde
formula. If coordinate j is sum_b c_j(b) b^r, then

  det(Delta coordinate_j(r+i)) =
    sum_(b_0,...,b_5) [prod_j c_j(b_j)(b_j-1)]
      [prod_(i<j)(b_j-b_i)] [prod_j b_j]^r.

The incremental Vandermonde product is accumulated along each prefix;
repeated bases are discarded immediately. Equality of the resulting
exponential-polynomial tables checks the identity for every exponent.

The sixth quotient coefficient is separately derived symbolically from
the original binomial/harmonic numerator and seed-quotient recurrence.
Finally, exact positivity at arguments 3 and 4 and leading-term domination
at argument 5 certify the full infinite range r >= 3. No floating-point
calculation or finite-range extrapolation is used. These supplemental
checks are not premises of the Lean proofs.

For r = 5+m, every negative remainder term c*b^r is at least
B^m*c*b^5 because 0 <= b <= B. Positive remainder terms can be discarded.
Thus the complete sum is at least B^m times the verified positive
domination margin at 5. Together with the two initial checks this proves
positivity throughout the stated range.
"""

from __future__ import annotations

import argparse
import ast
from collections import defaultdict
from fractions import Fraction
from math import comb, prod
from pathlib import Path
import re
import time

Table = list[tuple[int, int]]
Exponential = dict[int, Fraction]


def require(condition: bool, message: str) -> None:
    """Keep every check active under Python's -O option."""
    if not condition:
        raise ValueError(message)


def read_table(source: str, name: str) -> Table:
    match = re.search(
        rf"^def {re.escape(name)} : Table :=(.*?)"
        r"(?=^(?:def|theorem|private|end)\b|\Z)",
        source, re.MULTILINE | re.DOTALL)
    require(match is not None, f"Cannot find concrete table {name}")
    body = re.sub(r"/-.*?-/", "", match.group(1), flags=re.DOTALL)
    body = re.sub(r"--[^\n]*", "", body)
    tuple_pattern = r"\((\d+),\s*(-?\d+)\)"
    value = [(int(b), int(c)) for b, c in re.findall(tuple_pattern, body)]
    require(bool(value), f"No integer terms found in {name}")
    syntax = re.sub(tuple_pattern, "", body)
    syntax = re.sub(r"\s+", "", syntax).replace(":Table", "").replace("++", "")
    require(not re.sub(r"[][(),]", "", syntax),
            f"Unsupported nonliteral table expression in {name}")
    return value


def add(a: Exponential, b: Exponential, sign: int = 1) -> Exponential:
    result = defaultdict(Fraction, a)
    for base, coefficient in b.items():
        result[base] += sign * coefficient
    return {base: coefficient for base, coefficient in result.items() if coefficient}


def multiply(a: Exponential, b: Exponential) -> Exponential:
    result: defaultdict[int, Fraction] = defaultdict(Fraction)
    for x, c in a.items():
        for y, d in b.items():
            result[x * y] += c * d
    return {base: coefficient for base, coefficient in result.items() if coefficient}


def raw_coefficient(n: int) -> Exponential:
    """The exact exponential polynomial sum_k binom(2n+1,k)^r weight(n,k)."""
    size = 2 * n + 1
    harmonic = [Fraction(0)]
    for k in range(1, size + 1):
        harmonic.append(harmonic[-1] + Fraction(1, k))
    result: defaultdict[int, Fraction] = defaultdict(Fraction)
    for k in range(size + 1):
        result[comb(size, k)] += (
            (-1) ** (n + k) * (harmonic[k] - harmonic[size - k]))
    return {base: coefficient for base, coefficient in result.items() if coefficient}


def seed_coefficient(n: int) -> Exponential:
    result: defaultdict[int, Fraction] = defaultdict(Fraction)
    for k in range(2 * n + 1):
        result[comb(2 * n, k)] += Fraction((-1) ** (n + k))
    return {base: coefficient for base, coefficient in result.items() if coefficient}


def symbolic_quotient(degree: int) -> Exponential:
    """Formal division by the actual seed, whose constant coefficient is one."""
    seed = [seed_coefficient(n) for n in range(degree + 1)]
    require(seed[0] == {1: Fraction(1)}, "Unexpected seed constant coefficient")
    quotient: list[Exponential] = []
    for n in range(degree + 1):
        coefficient = raw_coefficient(n)
        for j in range(1, n + 1):
            coefficient = add(coefficient, multiply(seed[j], quotient[n - j]), -1)
        quotient.append(coefficient)
    return quotient[degree]


def parse_raw_six(source: str) -> Exponential:
    """Read the Lean RHS using a restricted exact-arithmetic AST interpreter."""
    match = re.search(
        r"private theorem raw_six \(r : ℕ\) : raw r 6 =\s*(.*?)\s*:= by",
        source, re.DOTALL)
    require(match is not None, "Cannot find raw_six identity")
    expression = re.sub(r"\s+", "", match.group(1)).replace("^", "**")

    def visit(node: ast.AST) -> Exponential:
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return {1: Fraction(node.value)} if node.value else {}
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return {base: -c for base, c in visit(node.operand).items()}
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                require(isinstance(node.left, ast.Constant)
                        and type(node.left.value) is int and node.left.value > 0
                        and isinstance(node.right, ast.Name) and node.right.id == "r",
                        "Unsupported exponential expression in raw_six")
                return {node.left.value: Fraction(1)}
            left, right = visit(node.left), visit(node.right)
            if isinstance(node.op, ast.Add):
                return add(left, right)
            if isinstance(node.op, ast.Sub):
                return add(left, right, -1)
            if isinstance(node.op, ast.Mult):
                return multiply(left, right)
            if isinstance(node.op, ast.Div):
                require(set(right) == {1} and right[1] != 0,
                        "Nonconstant denominator in raw_six")
                return {base: c / right[1] for base, c in left.items()}
        raise ValueError(f"Unsupported syntax in raw_six: {ast.dump(node)}")

    return visit(ast.parse(expression, mode="eval").body)


def vandermonde_expansion(columns: list[Table]) -> tuple[dict[int, int], int]:
    """Column multilinearity, without determinants or Laplace subminors."""
    weighted = [[(b, c * (b - 1)) for b, c in column if c * (b - 1)]
                for column in columns]
    actual: defaultdict[int, int] = defaultdict(int)
    selected = 0
    bases: list[int] = []
    width = len(weighted)

    def visit(depth: int, base_product: int, weight: int) -> None:
        nonlocal selected
        final = depth + 1 == width
        for base, coefficient in weighted[depth]:
            delta = 1
            for previous in bases:
                delta *= base - previous
                if delta == 0:
                    break
            if delta == 0:
                continue
            new_base = base_product * base
            new_weight = weight * coefficient * delta
            if final:
                actual[new_base] += new_weight
                selected += 1
            else:
                bases.append(base)
                visit(depth + 1, new_base, new_weight)
                bases.pop()

    visit(0, 1, 1)
    return {base: c for base, c in actual.items() if c}, selected


def verify(repository: Path) -> None:
    started = time.monotonic_ns()
    modules = repository / "BinomialPowerSums"
    quintic = (modules / "SignedPrescribedQuinticCertificate.lean").read_text()
    sextic = (modules / "SignedPrescribedSexticCertificate.lean").read_text()
    basic = (modules / "SignedSepticCertificate/Basic.lean").read_text()
    septic = (modules / "SignedPrescribedSepticCertificate.lean").read_text()
    theorem_source = (modules / "SignedPrescribedSeptic.lean").read_text()
    columns = [read_table(quintic, f"coordinate{i}") for i in range(1, 5)]
    columns += [read_table(sextic, "coordinate5"), read_table(basic, "coordinate6")]
    remainder = read_table(septic, "remainder")
    leading = re.search(
        r"^def certificate : Table :=\s*\((\d+),\s*(-?\d+)\)\s*::\s*remainder",
        septic, re.MULTILINE)
    require(leading is not None, "Cannot read certificate's leading term")
    first = (int(leading.group(1)), int(leading.group(2)))
    certificate = [first] + remainder
    require(len(certificate) == 11783, "Unexpected certificate term count")
    require(all(certificate[i][0] > certificate[i + 1][0]
                for i in range(len(certificate) - 1)),
            "Certificate bases must be strictly decreasing")
    require(all(base > 0 and c != 0 for base, c in certificate),
            "The sparse certificate contains a nonpositive base or zero coefficient")
    normalized = re.sub(r"\s+", "", basic)
    require("defcoordinates:Fin6→Table:="
            "![QuinticCertificate.coordinate1,QuinticCertificate.coordinate2,"
            "QuinticCertificate.coordinate3,QuinticCertificate.coordinate4,"
            "SexticCertificate.coordinate5,coordinate6]" in normalized,
            "The six coordinate selections have changed")
    require("defdeltaMatrix(ij:Fin6):Table:=shifti.val(difference(coordinatesj))"
            in normalized, "The difference matrix has changed")
    require(raw_coefficient(6) == parse_raw_six(theorem_source),
            "The raw_six identity differs from the original binomial/harmonic sum")
    theorem_normalized = re.sub(r"\s+", "", theorem_source)
    require("theoremreduced_six(s:ℕ):coeff6(halfReduceds)="
            "-(sexticCoordinate(s+1)+184721)/180180:=by" in theorem_normalized,
            "The stated sixth quotient normalization has changed")
    expected = {base: -Fraction(c, 180180) for base, c in columns[5]}
    require(1 not in expected, "coordinate6 must omit the constant offset")
    expected[1] = -Fraction(184721, 180180)
    require(symbolic_quotient(6) == expected,
            "The sixth quotient coefficient differs from coordinate6")
    print("Verified raw_six and coordinate6 symbolically from the binomial/harmonic recurrence.",
          flush=True)
    print(f"Expanding {prod(map(len, columns)):,} possible column tuples by Vandermonde products.",
          flush=True)
    actual, selected = vandermonde_expansion(columns)
    require(actual == dict(certificate), "Symbolic determinant differs from the Lean certificate")

    base, coefficient = first
    require(base == 104886381600 and coefficient > 0, "Unexpected or nonpositive leading term")
    initial = {r: sum(c * b**r for b, c in certificate) for r in (3, 4)}
    require(all(value > 0 for value in initial.values()), "Initial positivity fails")
    require(all(0 <= b <= base for b, _ in remainder), "A remainder base exceeds the leading base")
    dominance = coefficient * base**5 + sum(min(c, 0) * b**5 for b, c in remainder)
    require(dominance > 0, "Exact leading-term domination at argument 5 fails")

    print(f"Verified all {len(certificate):,} symbolic determinant coefficients.")
    print(f"Vandermonde expansion used {selected:,} nonzero distinct-base tuples.")
    print(f"Exact value at argument 3: {initial[3]}")
    print(f"Exact value at argument 4: {initial[4]}")
    print(f"Exact domination margin at argument 5: {dominance}")
    print("These exact inequalities certify positivity for every integer argument >= 3.")
    seconds, milliseconds = divmod((time.monotonic_ns() - started) // 1_000_000, 1000)
    print(f"Completed in {seconds}.{milliseconds:03d} seconds; no floating-point arithmetic")
    print("was used for any mathematical check. Lean remains the authoritative proof.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    verify(parser.parse_args().repo.resolve())


if __name__ == "__main__":
    main()
