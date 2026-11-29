#!/usr/bin/env python3
"""Global rank-11 obstruction for the paper-reconstructed correction (#27).

Input: Substitutionv2.tex from Li–Wang–Hu, https://arxiv.org/abs/2607.15069v2,
as in m4q_coordinate_deletion.py. Tested source SHA-256:
508513125de32a8bb6071e3c1568e319986af9dd73a86379e71a79943494eef3.
Run in a SageMath Python environment:

    timeout 300 python3 Programs/BilinearComplexity/m4q_projected_koszul.py SOURCE.tex

Source and border upper bound. The Appendix (TeX label sec-app) supplies 48
products U_i(t) tensor V_i(t) tensor W_i(t), with trace convention eq-mnpr.
The shared reconstruction checks the full Laurent identity from the Appendix
and takes the t^0 coefficient of the sum of the 12 products with a pole at 0:
terms 2, 4, 14, 17, 21, 27, 30, 31, 34, 40, 42, 47. All other 36 products
are regular as tensors, even if a printed factor is not. Their values at 0
have rank at most one by closedness of the simple cone with its vertex.
The sum of the 12 pole products equals the trace tensor minus the sum of those
36 regular products. It is a polynomial tensor curve, of rank at most 12 for
t != 0, with special fiber the correction. This uses coefficients of the
products themselves, not derivatives of factors or a choice of layer gauge.
The coordinate restrictions in reconstruct() are isomorphisms on the mode
supports (the column spaces of the mode flattenings). Inverting on these
supports recovers the uncompressed correction, so compression preserves both
rank and border rank by monotonicity under linear maps in both directions.

Global lower bound. In the compressed order (a,b,c)=(V,W,U), apply P below
to V only. The projected Koszul map is Lambda^2 Q^5 tensor W* ->
Lambda^3 Q^5 tensor U (W and U are the concise 8-dimensional modes). For a
simple tensor, it wedges on the left by its projected V factor and
contracts/replaces the other factors. Its rank is 0 or binomial(4,2)=6: for a
nonzero wedge factor choose it as the first basis vector, leaving six input
pairs that do not use it. A sum of 11 simple tensors has rank at most 66 in
this map, and the determinantal inequality is Zariski closed. The exact
67-minor below proves border rank exactly 12 over Qbar for the reconstructed
correction, and ordinary rank at least 12 over either Qbar or Q.

In deletion terms, the rank-update inequality rank(M-R) >= rank(M)-rank(R)
now gives rank K_2(P(C-r)) >= 61 for every scaled simple r, including when
its projected factor vanishes. A summand of an 11-term CP would leave ten
simple terms, giving rank at most 60. This extra necessary filter thus
excludes every direction and affine scale; a basis change merely transports
the projection and matrix. It does not show emptiness or classify components
of the original K_3-only compatibility locus. It rules out even a border-11
replacement of this correction while keeping these 36 specializations, not
other rank-47 routes.
The unavailable frozen issue data are not authenticated by this reconstruction.
"""

import argparse
import hashlib
from itertools import combinations
from pathlib import Path

from sage.all import GF, QQ, matrix

from m4q_coordinate_deletion import reconstruct


# Row i of the integer 5x8 projection P has ones in these positions, and zeros
# elsewhere. V coordinates are the reconstructed restrictions 0,1,2,4,8,9,10,12
# of the original row-major flattening (not positions in the frozen data).
PROJECTION = ((0, 6), (1,), (2, 7), (3, 5), (4, 7))
PAIRS = tuple(combinations(range(5), 2))
TRIPLES = tuple(combinations(range(5), 3))
OMIT_ROWS = (6, 21, 22, 23, 37, 47, 62, 68, 69, 70, 71, 76, 77)
OMIT_COLS = (13, 15, 21, 22, 23, 40, 41, 45, 47, 55, 71, 74, 75)


def projected_koszul(correction):
    projected = {(i, b, c): sum(correction[a, b, c] for a in support)
                 for i, support in enumerate(PROJECTION)
                 for b in range(8) for c in range(8)}

    def entry(row, col):
        t, c = divmod(row, 8)
        s, b = divmod(col, 8)
        triple, pair = TRIPLES[t], PAIRS[s]
        missing = [j for j in triple if j not in pair]
        if len(missing) != 1:
            return 0
        i, = missing
        return (-1)**triple.index(i) * projected[i, b, c]

    return matrix(QQ, 80, 80, entry)


def koszul_by_columns(correction):
    """Independent check: wedge each projected original basis vector by hand."""
    result = matrix(QQ, 80, 80)
    for a in range(8):
        wedge = matrix(QQ, 10, 10)
        for i, support in enumerate(PROJECTION):
            if a in support:
                for s, pair in enumerate(PAIRS):
                    if i not in pair:
                        t = TRIPLES.index(tuple(sorted((i,) + pair)))
                        wedge[t, s] += (-1)**sum(j < i for j in pair)
        result += wedge.tensor_product(matrix(QQ, 8, 8, lambda c, b: correction[a, b, c]))
    return result


def verify(correction):
    K = projected_koszul(correction)
    assert K == koszul_by_columns(correction)
    # Row 8*t+c, col 8*s+b; lexicographic triples t and pairs s, zero-based.
    # Use the fixed minor, without searching for pivots or a new projection.
    rows = [i for i in range(80) if i not in OMIT_ROWS]
    cols = [i for i in range(80) if i not in OMIT_COLS]
    minor = K.matrix_from_rows_and_columns(rows, cols)
    assert minor.dimensions() == (67, 67)
    assert minor.change_ring(GF(101)).det() == 27
    det = minor.det()
    assert det == -QQ(1)/2**43
    print('Projected Koszul 67-minor:', det, '(27 mod 101)', flush=True)
    rank = K.rank()
    assert rank == 67
    print('Projected Koszul rank over Q:', rank, flush=True)
    print('PASS: the reconstructed correction has geometric border rank 12; '
          'there is no rank-11 CP entry over Qbar or Q.')


def main():
    if not __debug__:
        raise SystemExit('Run without Python optimization: the verifier uses assertions.')
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('source', type=Path, help='arXiv:2607.15069v2 appendix TeX source file')
    args = parser.parse_args()
    raw = args.source.read_bytes()
    print('Input TeX SHA-256:', hashlib.sha256(raw).hexdigest(), flush=True)
    verify(reconstruct(raw.decode('utf-8')))


if __name__ == '__main__':
    main()
