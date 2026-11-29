#!/usr/bin/env python3
"""Characteristic-zero check for the reconstructed issue #19 pencils.

Input: unmodified appendix TeX (e.g. Substitutionv2.tex from the arXiv source
of https://arxiv.org/abs/2607.15069v2, Xin Li, Yu Wang, Shenglong Hu,
"Substitution and quotient of the isotropy group action"). Download the
TeX source from that version's "Other Formats" page and extract the file.
Use the Python interpreter in a SageMath environment (tested with 10.9):

  timeout 300 python3 Programs/BilinearComplexity/m4q_coordinate_deletion.py SOURCE.tex

No source TeX or data is bundled. This checks a paper reconstruction, not
identity with the unavailable frozen issue data at dacefeeaece7d7168c92076ae757ba7d80ff0439.
It does not classify the full deletion locus or decide ordinary tensor rank.

Coordinates: the three printed matrices are flattened in row-major trace
order (i,j),(j,k),(k,i). Keep the lexicographically first independent
coordinate restrictions in each mode of the constant correction tensor.
Name the resulting factors (a,b,c)=(V,W,U); W(a) means exterior multiplication
on the left by a, in lexicographic sorted-subset bases. The Koszul matrix
acts from Lambda^3 A tensor B* to Lambda^4 A tensor C. All indices printed
by the program are zero-based except the paper's term numbers.

Rank bound: for M of rank m and update R of rank q, put d_row=rank(R|ker M)
and d_col=rank(R mod im M). Then M(ker R) has dimension m-q+d_row, lies
in im(M-R) intersect im M, and im(M-R) projects with rank d_col in coker M.
Thus rank(M-R) >= m-q+d_row+d_col. Here q=35 away from the affine origin;
a nonzero constant minor on x=1 (scaled by x^10 off the chart), and a
separate test at x=0,y=1 (scaled by y^10), bound d_col for all nonzero
updates over Qbar. No generic-rank or finite-field inference is used.
"""

import argparse
import hashlib
import itertools as it
import re
from pathlib import Path

from sage.all import LaurentPolynomialRing, PolynomialRing, QQ, ZZ, matrix, vector


def reconstruct(text):
    R = LaurentPolynomialRing(QQ, 't')
    F = R.fraction_field()
    t = F(R.gen())
    heading = r'\section{A Parameterized Rational Solution'
    assert text.count(heading) == 1, 'could not locate the appendix'
    terms = re.findall(
        r'\$i=(\d+)\$\s*((?:&\s*\$\\begin\{matrix\}.*?\\end\{matrix\}\$\s*){3})',
        text.split(heading, 1)[1], re.S,
    )
    assert [int(i) for i, _ in terms] == list(range(1, 49))

    def affine(raw):
        # Parse the small appendix grammar without evaluating TeX as code.
        m = re.fullmatch(r'([+-]?)(\d*)t(?:([+-]\d+))?', raw)
        if m is not None:
            sign, coefficient, constant = m.groups()
            return F(ZZ(sign + (coefficient or '1'))) * t + ZZ(constant or '0')
        m = re.fullmatch(r'([+-]?\d+)([+-])(\d*)t', raw)
        if m is not None:
            constant, sign, coefficient = m.groups()
            return F(ZZ(sign + (coefficient or '1'))) * t + ZZ(constant)
        assert re.fullmatch(r'[+-]?\d+', raw), 'unsupported expression: ' + raw
        return F(ZZ(raw))

    def entry(raw):
        raw = re.sub(r'\s+', '', raw)
        m = re.fullmatch(r'(-?)\\tfrac\{([^{}]+)\}\{([^{}]+)\}', raw)
        if m is not None:
            sign, numerator, denominator = m.groups()
            return R((-1 if sign else 1) * affine(numerator) / affine(denominator))
        return R(affine(raw))

    products = []
    for _, term in terms:
        factors = [
            vector(R, [entry(s) for s in re.split(r'&|\\\\', rows)])
            for rows in re.findall(r'\\begin\{matrix\}(.*?)\\end\{matrix\}', term, re.S)
        ]
        assert len(factors) == 3 and all(len(v) == 16 for v in factors)
        u, v, w = factors
        products.append({(i, j, k): u[i]*v[j]*w[k] for i, j, k in it.product(
            u.nonzero_positions(), v.nonzero_positions(), w.nonzero_positions())})
    indices = list(it.product(range(16), repeat=3))
    mm = {(4*i+j, 4*j+k, 4*k+i) for i, j, k in it.product(range(4), repeat=3)}
    zero = R.zero()
    assert all(sum(d.get(ijk, zero) for d in products) == int(ijk in mm) for ijk in indices)
    bad = [i for i, d in enumerate(products) if any(p.valuation() < 0 for p in d.values())]
    assert len(bad) == 12
    print('Verified 48-term trace identity; pole terms:', [i+1 for i in bad], flush=True)
    correction = {ijk: sum(products[i].get(ijk, zero)[0] for i in bad) for ijk in indices}

    def mode_pivots(k):
        def coeff(i, j):
            ijk = [j//16, j%16]
            ijk.insert(k, i)
            return correction[tuple(ijk)]
        return matrix(QQ, 16, 256, coeff).transpose().pivots()

    u, v, w = [mode_pivots(k) for k in range(3)]
    assert (u, v, w) == ((0,1,2,3,4,5,6,7), (0,1,2,4,8,9,10,12), (0,2,4,6,8,9,10,11))
    print('Trace-coordinate pivots (U,V,W):', (u, v, w), flush=True)
    return {(a,b,c): correction[u[c],v[a],w[b]]
            for a,b,c in it.product(range(8), repeat=3)}


def wedges():
    cols = list(it.combinations(range(8), 3))
    rows = {s: i for i, s in enumerate(it.combinations(range(8), 4))}
    return [matrix(QQ, 70, 56, {
        (rows[tuple(sorted((a,) + s))], i): (-1)**sum(b < a for b in s)
        for i, s in enumerate(cols) if a not in s
    }) for a in range(8)]


def submatrix(M, rows, cols):
    return M.matrix_from_rows_and_columns(rows, cols)


def verify(correction):
    wedge = wedges()
    M = sum((A.tensor_product(matrix(QQ, 8, 8, lambda c, b: correction[a,b,c]))
             for a, A in enumerate(wedge)), matrix(QQ, 560, 448))
    m = M.rank()
    assert M.dimensions() == (560, 448) and m == 372
    L = M.left_kernel().basis_matrix()
    N = M.right_kernel().basis_matrix().transpose()
    print('Koszul shape, rank:', M.dimensions(), m, flush=True)
    P = PolynomialRing(QQ, 'z')
    z = P.gen()

    for a, c0, c1 in [(2, (0,4), (1,5)), (6, (2,6), (3,7))]:
        A = wedge[a]
        q = A.rank()
        assert q == 35

        def projected(c):
            return L * A.tensor_product(matrix(QQ, 8, 1, lambda i, _: int(i in c)))

        F, G = projected(c0), projected(c1)
        cols = F.pivots()[:10]
        rows = F.matrix_from_columns(cols).transpose().pivots()
        assert len(rows) == len(cols) == 10
        d = (submatrix(F, rows, cols).change_ring(P)
             + z * submatrix(G, rows, cols).change_ring(P)).det()
        assert d and d.degree() == 0, 'first chart needs a nonzero constant determinant'
        at_infinity = G.rank()
        assert at_infinity >= 10
        print(f'a={a}: first-chart minor rows={list(rows)} cols={list(cols)} det={d}; '
              f'x=0 incidence rank={at_infinity}', flush=True)

        for b in range(4):
            H = A.tensor_product(matrix(QQ, 1, 8, lambda _, j: int(j == b)))
            # Im(row update) factorizes through the injective map w |-> w tensor c,
            # so this rank on ker M is independent of nonzero c.
            d_row = (H*N).rank()
            lower = m - q + d_row + 10
            assert lower > 350
            print(f'  b={b}: d_row={d_row}, uniform rank lower bound={lower}', flush=True)
    print('PASS: reconstructed coordinate families have empty rank-at-most-350 loci over Qbar.')


def main():
    if not __debug__:
        raise SystemExit('Run without Python optimization: the verifier uses assertions.')
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('source', type=Path, help='arXiv appendix TeX source file')
    args = parser.parse_args()
    raw = args.source.read_bytes()
    print('Input TeX SHA-256:', hashlib.sha256(raw).hexdigest(), flush=True)
    verify(reconstruct(raw.decode('utf-8')))


if __name__ == '__main__':
    main()
