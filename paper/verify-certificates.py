"""Reproduce the finite checks for Appendix A of
'Binomial power sums, monodromy and arithmetic'.

Requires Python 3 and python-flint (tested with 0.9.0).
Run python verify-certificates.py for exponents 2 through 14 in both
families. Computations use integer and rational polynomials throughout.
The check reconstructs the primitive recurrence, verifies the full
certificate identity, and only then compares degrees and orders of
vanishing. These are tests at finite ranks, not a proof of sharpness.
"""
from itertools import combinations
from math import comb

from flint import fmpq_poly as Q
from flint import fmpz_poly as Z

n = Z([0, 1])
one = Z([1])


def exact(a, b):
    quotient, remainder = divmod(a, b)
    assert not remainder
    return quotient


def order_at_negative_row(a, j):
    assert a
    order = 0
    while not a(-j):
        a = exact(a, n + j)
        order += 1
    return order


def gcd_all(polys):
    g = Z()
    for a in polys:
        g = g.gcd(a)
        if g == 1:
            break
    return g


def determinant(columns):
    """Laplace expansion along the final column of each submatrix."""
    size = len(columns)
    minors = {0: one}
    for j, col in enumerate(columns):
        for rows in combinations(range(size), j + 1):
            mask = sum(1 << i for i in rows)
            minors[mask] = sum(
                (-1)**(j - h) * col[i] * minors[mask ^ (1 << i)]
                for h, i in enumerate(rows)
            )
    return minors[(1 << size) - 1]


def degree_bound(r, q, m):
    if q == 1:
        if r % 2 == 0:
            return (m**3 - m) // 3 + 1
        return (4*m**3 - 6*m**2 + 8*m + 3*((-1)**m - 1)) // 12
    if r % 2 == 0:
        return m*(2*m**2 + 1) // 3
    return (2*m**3 + 3*m**2 - 2*m + 3) // 3


def construct_columns(r, eps, q, m, L, b):
    # A vector lists ascending coefficients in k, each a polynomial in n.
    rows = []
    basis = [one]
    for a in range(m, -1, -1):
        scale = one
        for h in range(1, q*a + 1):
            scale = scale * (n + h)**r
        rows.append([c * scale for c in basis])
        if a:
            for h in range(q*a, q*(a - 1), -1):
                for _ in range(r):
                    basis = ([basis[0] * (n + h)]
                             + [basis[i] * (n + h) - basis[i-1]
                                for i in range(1, len(basis))]
                             + [-basis[-1]])
    rows.reverse()
    # Delta k^d = eps*(n+L-k)^r*(k+1)^d - k^(r+d).
    # When b = r-1 the top terms have already cancelled.
    product = [eps * (-1)**z * comb(r, z) * (n + L)**(r-z)
               for z in range(r+1)]
    delta = []
    for d in range(r*L - b + 1):
        col = [sum((product[z]*comb(d, h-z)
                    for z in range(max(0, h-d), min(h, r)+1)), Z())
               for h in range(d + b + 1)]
        if b == r:
            col[-1] -= 1
        assert col[-1] == (-2 if b == r else d-r*(n+L))
        delta.append(col)
    return rows, delta


def recurrence(rows, delta, b):
    # Pseudo-division avoids fractions. Remainders are symmetric about
    # (n+L)/2, so even-index coordinates determine the full remainder.
    columns, scales = [], []
    for row in rows:
        current, scale = row[:], one
        while len(current) > b:
            u = current.pop()
            if not u:
                continue
            col = delta[len(current)-b]
            v = col[-1]
            current = [v*a-u*c for a, c in zip(current, col[:-1])]
            scale = scale * v
        current = (current + [Z()] * (b - len(current)))[::2]
        g = gcd_all(current + [scale])
        scales.append(exact(scale, g))
        columns.append([exact(a, g) for a in current])
    p = [(-1)**a * scale * determinant(columns[:a] + columns[a+1:])
         for a, scale in enumerate(scales)]
    g = gcd_all(p)
    assert g
    p = [exact(a, g) for a in p]
    if p[-1].leading_coefficient() < 0:
        p = [-a for a in p]
    assert gcd_all(p) == 1
    return p


def certificate(rows, delta, p, r, L, b):
    # Independently divide the unreduced combination over Q[n].
    current = [Q() for _ in range(r*L + 1)]
    for u, row in zip(p, rows):
        for h, value in enumerate(row):
            current[h] += Q(u*value)
    desc = []
    while len(current) > b:
        w = current.pop()
        col = delta[len(current)-b]
        t = exact(w, Q(col[-1]))
        desc.append(t)
        current = [a-t*Q(u) for a, u in zip(current, col[:-1])]
    assert not any(current)
    return desc[::-1]


def check(r, eps):
    q = 1 if eps == 1 else 2
    m = (r + int(eps == 1)) // 2
    L = q*m
    b = r - int(eps*(-1)**r == 1)
    rows, delta = construct_columns(r, eps, q, m, L, b)
    p = recurrence(rows, delta, b)
    H = certificate(rows, delta, p, r, L, b)
    D = max(a.degree() for a in p)
    assert D == p[0].degree() == p[m].degree() == degree_bound(r, q, m)
    assert H[-1] and len(H) - 1 + r == r*L + int(b < r)
    assert max(a.degree() for a in H) == D + r*(L-1) - int(q == 1 and r % 6 == 0)
    content = gcd_all([a.numer() for a in H])
    expected = one
    for j in range(1, L + 1):
        d = r - 1 - (4 // q)*(L-j)
        assert order_at_negative_row(content, j) == max(0, -d)
        for a in range(m+1):
            assert order_at_negative_row(p[a], j) == max(0, -d if q*a < j else d)
        expected = expected * (n+j)**max(0, -d)
    assert content.degree() == expected.degree()
    for t in range(0, 21, q):
        assert sum(p[a](t) * sum(eps**k * comb(t+q*a, k)**r
                                 for k in range(t+q*a+1)) for a in range(m+1)) == 0
    print('F' if eps == 1 else 'T', r, m, D, content.degree(), flush=True)
    return L, L*(m+1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without the -O flag. The verification uses assertions.')
    print('family exponent order degree certificate_content_degree', flush=True)
    totals = [check(r, eps) for r in range(2, 15) for eps in (1, -1)]
    print('Verified', len(totals), 'recurrences,', sum(t[0] for t in totals),
          'certificate orders and', sum(t[1] for t in totals),
          'recurrence coefficient orders.')
