"""Exact bounded source checks; run with /opt/sage-10.9/bin/python.
Publisher DOI 10.1007/s40993-025-00684-0, Tables2–3 pp.8–9.
PRINTED_LC_ROWS is the literal PDF-dot transcription, not computed data.
No floating-point arithmetic, external data file, infinite-tail claim, or
minimal-cutoff claim. Parent may extend these checks independently.
"""
import sys, time
from sage.all import Partitions, ZZ
from sage.version import version
start=time.perf_counter()
print('interpreter',sys.executable)
print('Sage',version)
def count_dp(k,N):
    c=[ZZ(0)]*(N+1);c[0]=ZZ(1)
    for a in range(1,N+1):
        if k and a%k==0: continue
        for n in range(a,N+1): c[n]+=c[n-a]
    return c
p=count_dp(0,46)
for n in range(27):
    assert p[n]==len(list(Partitions(n)))
for k in range(2,9):
    c=count_dp(k,12)
    for n in range(13):
        literal=[q for q in Partitions(n) if all(a%k for a in q)]
        assert c[n]==len(literal)
print('source objects at n=0',list(Partitions(0)))
print('source objects k=2 n=4',[list(q) for q in Partitions(4) if all(a%2 for a in q)])
print('ordinary DP vs literal partitions 0..26 PASS')
print('regular DP vs literal partitions k=2..8 n=0..12 PASS')
print('p24,p25,p26',p[24:27])
print('p25^2',p[25]**2,'p24*p26',p[24]*p[26], 'signed difference',p[25]**2-p[24]*p[26])
assert p[25]**2 < p[24]*p[26]
print('literal printed ordinary iff REFUTED at n=25')
PRINTED_LC_ROWS = {2: [2, 4, 8, 11, 13, 14, 16, 17, 19, 20, 23, 26, 29, 32],
 3: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45],
 4: [1, 4, 8, 11, 13, 16],
 5: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41],
 6: [1, 3, 5, 7, 9, 11],
 7: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35],
 8: [1, 3, 5, 7, 11, 13, 17, 19],
 9: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33],
 10: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19],
 11: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31],
 12: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21],
 13: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31],
 14: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23],
 15: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29],
 16: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 17: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29],
 18: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 19: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29],
 20: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 21: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29],
 22: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 23: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29],
 24: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 25: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 26: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 27: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27],
 28: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 29: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29],
 30: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 31: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 32: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 33: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 34: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25],
 35: [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25]}
for k in range(2,36):
    c=count_dp(k,46)
    actual=[n for n in range(1,46) if c[n]**2<c[n-1]*c[n+1]]
    assert actual==PRINTED_LC_ROWS[k],(k,actual,PRINTED_LC_ROWS[k])
print('all 1530 table cells k=2..35 n=1..45 agree with exact DP')
c=count_dp(10,8)
print('k=10 reversed equality witness (6,2):',c[6]*c[2],c[8])
assert c[6]*c[2]==c[8]
print('nonsymmetric table reading would incorrectly claim strict success at (6,2)')
print('elapsed_seconds',format(time.perf_counter()-start,'.6f'))
print('PASS (bounded semantic checks, not infinite-tail proofs)')
