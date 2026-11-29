#!/usr/bin/env python3
"""Check #28's basis and exact second-order witnesses without producer elimination.

  (ulimit -v 3000000; OPENBLAS_NUM_THREADS=1 timeout 100 python3 validate_m4q_tangent28.py SOURCE.tex CERT.json)

Use the Python interpreter in a SageMath environment (tested with 10.9).

The source parser is shared. All linear/second-order identities are built
again from factor products, and independent finite-field rank checks use Sage.
"""
import hashlib
import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

from sage.all import GF, matrix

from m4q_tangent28 import appendix, polynomial_product, value_and_velocity, verify_identity


P = 65521
I = range(16)


def directions(factors):
    gauges = []
    zero = (0,)*16
    for s, (u, v, w) in enumerate(factors):
        for a, b in [(u, zero), (zero, v)]:
            gauges.append([0]*(48*s) + list(a)+list(b)+[-x for x in w]+[0]*(48*(47-s)))
    group = []
    for n, a, b in product(range(3), range(4), range(4)):
        d = [0]*2304
        for s, T in enumerate(factors):
            prev = (n-1)%3
            for k in range(4):
                d[48*s+16*n+4*a+k] = T[n][4*b+k]
                d[48*s+16*prev+4*k+b] = -T[prev][4*k+a]
        group.append(d)
    return gauges, group


def to_terms(x):
    return [tuple(x[48*s+16*m:48*s+16*(m+1)] for m in range(3)) for s in range(48)]


def fac_products(out, u, v, w):
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v):
                if b:
                    for k, c in enumerate(w):
                        out[256*i+16*j+k] += a*b*c


def derivative(factors, x):
    out = [0]*4096
    for (u,v,w), (a,b,c) in zip(factors, to_terms(x), strict=True):
        fac_products(out, a,v,w)
        fac_products(out, u,b,w)
        fac_products(out, u,v,c)
    return out


def square(factors, x):
    out = [0]*4096
    for (u,v,w), (a,b,c) in zip(factors, to_terms(x), strict=True):
        fac_products(out, a,b,w)
        fac_products(out, a,v,c)
        fac_products(out, u,b,c)
    return out


def rank_stabilizer(F):
    mm = [(4*i+j, 4*j+k, 4*k+i) for i,j,k in product(range(4), repeat=3)]
    data = {}
    for q, a, old in product(range(3), I, mm):
        col = 256*q+16*a+old[q]
        i,j,k = old[:q]+(a,)+old[q+1:]
        row = 256*i+16*j+k
        data[row,col] = 1
    # An integral matrix, so rank over F is a certified lower bound over Q.
    assert matrix(F, 4096, 768, data, sparse=False).rank() == 721


def rank_jacobian(F, factors, lut):
    data = {}
    for i,j,k in product(I, repeat=3):
        row = 256*i + 16*j + k
        for s, (u,v,w) in enumerate(factors):
            for col, value in [(lut[48*s+i],v[j]*w[k]),
                               (lut[48*s+16+j],u[i]*w[k]),
                               (lut[48*s+32+k],u[i]*v[j])]:
                if value and col is not None:
                    data[row,col] = value
    assert matrix(F, 4096, 2208, data, sparse=False).rank() == 2153


def verify_family(C0, gauges, velocity, dropped):
    raw = [x for T in velocity for v in T for x in v]
    v = raw[:]
    # Mod out the omitted two coordinates using the raw gauge generators.
    for j,g in zip(dropped, gauges, strict=True):
        a = Fraction(v[j], g[j])
        v = [x-a*y if y else x for x,y in zip(v,g)]
    s = next(j for j,x in enumerate(C0) if x)
    scale = Fraction(v[s], C0[s])
    assert scale and all(x==scale*y for x,y in zip(v,C0))


def verify_displayed_path(terms):
    # A nonzero Laurent monomial is nowhere zero on the punctured line.
    # Most pairs have distinct support witnessed by such a coordinate; for
    # the others use a two-row minor (row-major tensor coordinate numbers).
    columns = [{i:p for i, entries in enumerate(product(*term))
                if (p := polynomial_product(*entries))} for term in terms]
    assert all(any(len(p)==1 for p in c.values()) for c in columns)
    exceptional = {(9,28):(512,513), (22,32):(8,10), (25,35):(0,1)}
    for a,b in combinations(range(1,49),2):
        u,v = columns[a-1], columns[b-1]
        if (any(len(u[i])==1 for i in u.keys()-v.keys()) or
            any(len(v[i])==1 for i in v.keys()-u.keys())):
            continue
        r,s = exceptional[a,b]
        x = polynomial_product(u.get(r,{}), v.get(s,{}))
        y = polynomial_product(v.get(r,{}), u.get(s,{}))
        assert sum(x.get(i,0)!=y.get(i,0) for i in x.keys()|y.keys()) == 1
    # Term products themselves, not just their factor representatives, have
    # poles at these ends. Factor gauges cannot repair such a pole.
    powers = {k for col in columns for p in col.values() for k in p}
    assert min(powers)<0<max(powers)
    print('Displayed path: no zero or proportional pair at nonzero t; term-product poles at 0 and infinity',
          flush=True)


def main(source, cert):
    assert __debug__, 'run with Python assertions enabled'
    ts = appendix(source)
    verify_identity(ts)
    factors, velocity = value_and_velocity(ts)
    raw = Path(cert).read_bytes()
    obj = json.loads(raw)
    print('TeX SHA-256', hashlib.sha256(Path(source).read_bytes()).hexdigest(), flush=True)
    print('Certificate SHA-256', hashlib.sha256(raw).hexdigest(), flush=True)
    pairs = list(combinations_with_replacement(range(10),2))
    assert obj['pairs'] == [list(p) for p in pairs]
    assert len(obj['C']) == 10 and len(obj['lifts']) == len(pairs) == 55
    dropped = [48*s+16*m+next(i for i,x in enumerate(T[m]) if x)
               for s,T in enumerate(factors) for m in range(2)]
    cols = sorted(set(range(2304))-set(dropped))
    lookup = {q:i for i,q in enumerate(cols)}
    lut = [lookup.get(q) for q in range(2304)]
    def embed(v):
        assert len(v) == 2208 and all(type(x) is int for x in v)
        return [0 if q is None else v[q] for q in lut]
    C = list(map(embed, obj['C']))
    F = GF(P)
    rank_jacobian(F, factors, lut)
    rank_stabilizer(F)
    print('Modular ranks: J_slice=2153, infinitesimal ambient action on M4=721', flush=True)
    gauges, group = directions(factors)
    assert matrix(F, gauges+group).rank()==141
    assert matrix(F, gauges+group+C[:1]).rank()==142
    assert matrix(F, gauges+group+C).rank()==151
    assert all(not any(derivative(factors,x)) for x in gauges+group+C)
    verify_family(C[0], gauges, velocity, dropped)
    print('151 independent exact raw kernel directions; dictionary rank 142; family representative verified', flush=True)
    squares = [square(factors, x) for x in C]
    for (a,b), (d,numerator) in zip(pairs, obj['lifts'], strict=True):
        assert type(d) is int and d>0
        if a==b:
            rhs = squares[a]
        else:
            v = [x+y for x,y in zip(C[a],C[b])]
            rhs = [x-y-z for x,y,z in zip(square(factors,v), squares[a], squares[b])]
        assert derivative(factors, embed(numerator)) == [d*x for x in rhs], (a,b)
    print('PASS: 55 original rational acceleration identities (10 squares and 45 mixed terms)', flush=True)
    verify_displayed_path(ts)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    if len(sys.argv) != 3:
        raise SystemExit(f'Usage: {sys.argv[0]} SOURCE.tex CERT.json')
    main(*sys.argv[1:])
