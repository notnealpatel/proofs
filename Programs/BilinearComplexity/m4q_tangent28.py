#!/usr/bin/env python3
"""Reconstruct issue #28 from the Li--Wang--Hu arXiv:2607.15069v2 appendix.

Run on the exact public Substitutionv2.tex (no frozen tracker data):
  (ulimit -v 1000000; timeout 100 python3 m4q_tangent28.py SOURCE.tex CERT.json)

Mathematical conventions: U,V,W are row-major with trace indices
(i,j),(j,k),(k,i). Scale all three factors by 8 to make the t=1/4 point
integral; the target scales by 8^3. In each term retain all raw velocity
coordinates except the first nonzero base entries in U and V. The two
independent term gauges project to an isomorphism on these two omitted
coordinates, so the slice loses precisely the 96 scaling directions.

A bounded sparse integer elimination with primitive rows produces a kernel
and an echelon replay on the 55 second-degree coefficients. The certificate
contains the 10 tangent vectors C modulo the gauge/stabilizer orbit (C[0]
is the projected family derivative, up to nonzero scalar), and (d,n) for
each coefficient b of Q(sum y_a C[a]) in lexicographic pair order. Here
Q is the coefficient of z^2 in F(P+z v); the witnesses satisfy J*n=d*b,
so -n/d is a second-order correction. The validator checks the identities
against the original tensor expressions, without replaying elimination.
"""
import hashlib
import heapq
import json
import re
import sys
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path
from time import monotonic

SOURCE_HASH = '508513125de32a8bb6071e3c1568e319986af9dd73a86379e71a79943494eef3'
IX = range(16)

def appendix(path):
    raw = Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SOURCE_HASH
    tail = raw.decode().split('\\section{A Parameterized Rational Solution in ')[1]
    table = tail.split('\\endlastfoot', 1)[1].split('\\end{longtable}', 1)[0]
    pieces = re.split(r'\$i=(\d+)\$', table)
    assert not pieces[0].strip() and list(map(int, pieces[1::2])) == list(range(1,49))
    def poly(s):
        tokens = re.findall(r'[+-]?(?:[0-9]+t?|t)', s)
        assert ''.join(tokens) == s
        d = defaultdict(int)
        for tok in tokens:
            k = tok.endswith('t')
            c = tok[:-1] if k else tok
            d[int(k)] += int(c if c not in ('','+','-') else c+'1')
        return d
    def entry(s):
        s = ''.join(s.split())
        f = re.fullmatch(r'(-?)\\tfrac\{(.*?)\}\{(.*?)\}',s)
        if f is None: return dict(poly(s))
        sign, num, den = f.groups()
        [(shift,d)] = [(k,d) for k,d in poly(den).items() if d]
        return {k-shift: Q(-v if sign else v,d) for k,v in poly(num).items() if v}
    out = []
    for txt in pieces[2::2]:
        blocks = re.findall(r'\\begin\{matrix\}(.*?)\\end\{matrix\}',txt,re.S)
        assert len(blocks)==3
        term = []
        for block in blocks:
            rows = [r.split('&') for r in block.strip().split(r'\\')]
            assert len(rows)==4 and all(len(r)==4 for r in rows)
            term.append(tuple(entry(x) for row in rows for x in row))
        out.append(tuple(term))
    return out

def sparse(v):
    return [(i,x) for i,x in enumerate(v) if x]

def polynomial_product(*polynomials):
    """Product of the sparse Laurent coefficient dictionaries from TeX."""
    out = defaultdict(Q)
    for monomials in product(*(p.items() for p in polynomials)):
        k, c = 0, 1
        for exponent, coefficient in monomials:
            k += exponent
            c *= coefficient
        out[k] += c
    return {k: c for k, c in out.items() if c}


def verify_identity(terms):
    lhs = defaultdict(Q)
    for term in terms:
        for row, entries in enumerate(product(*term)):
            for k, c in polynomial_product(*entries).items():
                lhs[row, k] += c
    for i,j,k in product(range(4),repeat=3):
        lhs[cod(4*i+j,4*j+k,4*k+i),0] -= 1
    assert not any(lhs.values())


def value_and_velocity(terms):
    t = Q(1,4)
    factors = [[tuple(8*sum(c*t**k for k,c in e.items()) for e in v) for v in T] for T in terms]
    assert all(x.denominator==1 for T in factors for v in T for x in v)
    factors = [[tuple(map(int,v)) for v in T] for T in factors]
    vel = [[tuple(8*sum(k*c*t**(k-1) for k,c in e.items()) for e in v) for v in T] for T in terms]
    assert all(x.denominator==1 for T in vel for v in T for x in v)
    vel = [[tuple(map(int,v)) for v in T] for T in vel]
    return factors,vel


def cod(i,j,k): return 256*i+16*j+k

def jacobian(factors):
    J = [{} for _ in range(4096)]
    cols = []
    for n,T in enumerate(factors):
        nz = [sparse(v) for v in T]
        assert all(nz)
        for mode in range(3):
            for q in IX:
                if mode<2 and q==nz[mode][0][0]: continue
                c = len(cols)
                cols.append((n,mode,q))
                adj = nz[:]
                adj[mode] = [(q,1)]
                for (i,u),(j,v),(k,w) in product(*adj):
                    J[cod(i,j,k)][c] = u*v*w
    assert len(cols)==2208
    return J,cols



def echelon(J, ncols):
    """Integer row elimination; choose a pivot among at most 20 light rows."""
    rows = [a.copy() for a in J]
    cols = [set() for _ in range(ncols)]
    for i,r in enumerate(rows):
        for j in r:
            cols[j].add(i)
    weights = [(len(row),i) for i,row in enumerate(rows) if row]
    heapq.heapify(weights)
    isactive = [True]*len(rows)
    pivots = []
    np = 0
    started = monotonic()
    while weights:
        candidates = []
        indices = set()
        best = None
        while weights and len(candidates)<20:
            w,i = heapq.heappop(weights)
            if not isactive[i] or len(rows[i])!=w or i in indices: continue
            indices.add(i)
            candidates.append((w,i))
            r = rows[i]
            c = min(r, key=lambda j:(len(cols[j]),abs(r[j]),j))
            a = (w-1)*(len(cols[c])-1), abs(r[c]), w, i, c
            if best is None or a<best: best=a
            if not a[0]: break
        if best is None: break
        _,_,w,p,c=best
        for el in candidates:
            if el[1]!=p: heapq.heappush(weights,el)
        isactive[p]=False
        prow=rows[p]
        for j in prow: cols[j].remove(p)
        a=prow[c]
        ops=[]
        for i in sorted(cols[c]):
            old=rows[i]
            b=old[c]
            g=gcd(a,b)
            s,t=a//g,b//g
            new={j:v*s for j,v in old.items()} if s!=1 else old.copy()
            for j,v in prow.items(): new[j]=new.get(j,0)-v*t
            new={j:x for j,x in new.items() if x}
            d=gcd(*new.values()) or 1
            if d!=1: new={j:x//d for j,x in new.items()}
            assert max((x.bit_length() for x in new.values()), default=0) <= 256, 'coefficient cap'
            assert c not in new
            for j in old.keys()-new.keys(): cols[j].remove(i)
            for j in new.keys()-old.keys(): cols[j].add(i)
            rows[i]=new
            if new: heapq.heappush(weights,(len(new),i))
            ops.append((i,s,t,d))
        assert not cols[c]
        pivots.append((p,c,ops))
        np+=len(ops)
        assert np<=2_000_000,'row operation cap'
        if len(pivots)%300==0:
            nnz=sum(map(len,cols))
            assert nnz<=1_000_000, 'fill cap'
            print('Pivots',len(pivots),'active nonzeros',nnz,'seconds',round(monotonic()-started,2),flush=True)
    assert all(not row for i,row in enumerate(rows) if isactive[i])
    return pivots,rows


def kernel(A,ncols,pivots,rows):
    fixed={c for p,c,ops in pivots}
    basis=[]
    for free in sorted(set(range(ncols))-fixed):
        v=[Q(0)]*ncols
        v[free]=Q(1)
        for p,c,ops in reversed(pivots):
            r=rows[p]
            v[c]=-sum((v[j]*a for j,a in r.items() if j!=c and v[j]), Q(0))/r[c]
        d=lcm(*(x.denominator for x in v))
        v=tuple(int(x*d) for x in v)
        assert all(sum(v[j]*a for j,a in r.items())==0 for r in A), 'direct multiplication check'
        basis.append(v)
    return basis


def left(q,v,i):
    a,b=divmod(q,4); c,d=divmod(i,4)
    return v[4*b+d] if a==c else 0


def right(q,v,i):
    a,b=divmod(q,4); c,d=divmod(i,4)
    return v[4*c+a] if b==d else 0


def group_dirs(fs):
    for a in range(3):
        for q in IX:
            yield [[tuple(
                left(q,T[m],i) if m==a else -right(q,T[m],i) if (m+1)%3==a else 0
                for i in IX) for m in range(3)] for T in fs]


def project(fs,v,cs):
    coeff = [tuple(Q(v[s][m][i],f) for m in range(2) for i,f in sparse(T[m])[:1]) for s,T in enumerate(fs)]
    out=[]
    for s,m,i in cs:
        a,b=coeff[s]
        c = v[s][m][i] - (a,b,-a-b)[m]*fs[s][m][i]
        out.append(c)
    d=lcm(*(x.denominator for x in out))
    return tuple(int(x*d) for x in out)


def unpack(v,cs):
    out = [[[0 for i in IX] for m in range(3)] for s in range(48)]
    for x,(s,m,i) in zip(v,cs,strict=True): out[s][m][i]=x
    return out


def select(J,K,fs,vs,cs,pivots):
    free = sorted(set(range(len(cs)))-{c for p,c,ops in pivots})
    dirs = [project(fs,v,cs) for v in group_dirs(fs)]
    fam = project(fs,vs,cs)
    assert all(sum(row[j]*v[j] for j in row)==0 for v in [*dirs,fam] for row in J)
    G=[]; C=[]; P={}
    for v in [*dirs,fam,*K]:
        a=[v[i]%65521 for i in free]
        for c,b in P.items():
            f=a[c]
            if f: a=[(x-f*y)%65521 for x,y in zip(a,b)]
        c=next((j for j,x in enumerate(a) if x),None)
        if c is None:
            assert v is not fam
            continue
        inv=pow(a[c],-1,65521)
        P[c]=[x*inv%65521 for x in a]
        (G if len(G)<45 else C).append(v)
    assert len(G)==45 and len(C)==10 and C[0] is fam
    assert all(v in dirs for v in G)
    print('MOD_65521 AND Q group rank 45, group+family rank 46, complement basis length 10 (family plus 9)',flush=True)
    return C


def quadratic(fs,C,cs):
    cs=[unpack(v,cs) for v in C]
    base = [[sparse(v) for v in T] for T in fs]
    dirs = [[[sparse(v) for v in T] for T in D] for D in cs]
    pairs=list(combinations_with_replacement(range(len(cs)),2))
    out=[[0]*len(pairs) for _ in range(4096)]
    for h,(a,b) in enumerate(pairs):
        for s,F in enumerate(base):
            for i,j in [(0,1),(0,2),(1,2)]:
                for A,B in [(a,b),(b,a)] if a!=b else [(a,b)]:
                    vv=F[:]; vv[i]=dirs[A][s][i]; vv[j]=dirs[B][s][j]
                    for (q,x),(r,y),(t,z) in product(*vv):
                        out[cod(q,r,t)][h]+=x*y*z
    return out,pairs


def replay(B,pivots):
    # Each transformed RHS row has a common denominator. Do not separately
    # scale RHS rows when the matching left-hand row happens to be zero.
    den=[1]*len(B); data=[v[:] for v in B]
    for p,c,ops in pivots:
        prow=data[p]; q0=den[p]
        for i,s,t,d in ops:
            q1=den[i]
            if q0==q1: s1=s; t1=t; dd=q0*d
            else:
                q=lcm(q0,q1); s1=(q//q1)*s; t1=(q//q0)*t; dd=q*d
            B1=[s1*x-t1*y for x,y in zip(data[i],prow)]
            g=gcd(dd,*B1)
            if g!=1: B1=[x//g for x in B1]; dd//=g
            assert dd.bit_length()<=256 and max(map(int.bit_length,B1),default=0)<=256
            data[i]=B1; den[i]=dd
    return data,den


def correction(J,B,pivots,rows,rb,rden,j):
    # Solve J*x=B[:,j] using pivot equations with free x=0.
    v=[Q(0)]*2208
    for p,c,_ in reversed(pivots):
        r=rows[p]
        v[c]=(Q(rb[p][j],rden[p])-sum((v[k]*a for k,a in r.items() if k!=c and v[k]),Q(0)))/r[c]
    d=lcm(*(x.denominator for x in v))
    v=tuple(int(x*d) for x in v)
    assert all(sum(v[k]*a for k,a in r.items())==d*b[j] for r,b in zip(J,B))
    return d,v



def main(path, cert):
    ts=appendix(path)
    verify_identity(ts)
    print('Verified Laurent trace identity; TeX SHA-256',SOURCE_HASH,flush=True)
    fs,vs=value_and_velocity(ts)
    J,cs=jacobian(fs)
    pivots,rows=echelon(J,len(cs))
    K=kernel(J,len(cs),pivots,rows)
    assert len(pivots)==2153 and len(K)==55
    print('Rational J_slice rank',len(pivots),'integer row operations',
          sum(len(ops) for _,_,ops in pivots),flush=True)
    C=select(J,K,fs,vs,cs,pivots)
    B,pairs=quadratic(fs,C,cs)
    rb,rden=replay(B,pivots)
    pivot_rows={p for p,_,_ in pivots}
    assert all(not any(row) for i,row in enumerate(rb) if i not in pivot_rows)
    lifts=[correction(J,B,pivots,rows,rb,rden,j) for j in range(len(pairs))]
    data=(json.dumps(dict(C=C,pairs=pairs,lifts=lifts),separators=(',',':'))+'\n').encode()
    Path(cert).write_bytes(data)
    print('Exact correction identities checked',len(lifts),flush=True)
    print('Certificate SHA-256',hashlib.sha256(data).hexdigest(),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    if len(sys.argv)!=3:
        raise SystemExit(f'Usage: {sys.argv[0]} SOURCE.tex CERT.json')
    main(*sys.argv[1:])
