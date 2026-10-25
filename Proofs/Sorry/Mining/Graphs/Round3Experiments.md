# Round 3 experiments: exact rational point witnesses for GGR 1984

## Outcome and scope

This round tests the two maximal-rank calculations recalled in A. Geramita, D. Gregory, and L. Roberts, *Monomial ideals and points in projective space*, Rend. Sem. Mat. Univ. Politec. Torino 42(2) (1984), pp. 1–5. The primary source was read directly; the separate `Round3SourceInventory.md` owns the bibliographic and source-version audit.

The experiment found **18 explicit configurations over `QQ`**, one for every

- `n = 2`, `4 ≤ s ≤ 10`, and
- `n = 3`, `5 ≤ s ≤ 15`.

Every case has `s > n` and least degree `d ≥ 2`. All 18 configurations pass:

1. distinctness and the source’s generic-`s`-position Hilbert-function definition in every degree;
2. the actual coordinate-product rank for `R₁ I_d ⊆ I_{d+1}`;
3. the simultaneous `X₁,…,X_n` socle calculation in the actual Artinian reduction; and
4. the applicable strict-case or equality-threshold historical numerical value.

This is bounded exact evidence. Each listed point set certifies **its own** properties. This note does not prove a universal assertion, does not formalize the openness bridge mentioned by the source, does not claim that every configuration in generic `s`-position has these ranks, and does not assert that either historical conjecture is open today.

Artifacts:

- executable: `round3_experiment.py`;
- complete certificate data: `round3-experiment-results.json`;
- captured summary and runtime: `round3-experiment.log`;
- exact public-API documentation lookup: `round3-sagedoc.json`.

No Lean file, manifest, source inventory, or descendant was edited.

## Source assertions versus experimental specialization

The following are the source-side statements used in the computation.

Let `P₁,…,P_s` be distinct rational points in projective `n`-space, `R = k[X₀,…,X_n]`, `I` their homogeneous vanishing ideal, and `A=R/I`. The source defines generic `s`-position by

```text
H(A,t) = min(binomial(t+n,n), s)  for every t ≥ 0.
```

It takes `d` to be the least integer with `binomial(d+n,n) ≥ s`. In the strict case `s < binomial(d+n,n)`, the recalled Ideal Generation Conjecture asks for

```text
dim(R₁ I_d) = min((n+1) dim(I_d), dim(I_{d+1})).
```

Using the source-reported generation in degrees `d,d+1`, this gives

```text
ν(I) = dim(I_d) + dim(I_{d+1}) - dim(R₁ I_d).
```

After choosing `X₀` regular and putting `B=A/X₀A`, let

```text
h = dim(B_d) = s - binomial(d+n-1,n).
```

For the strict cases with `d ≥ 2`, the source’s type value is

```text
max(h, h + binomial(d+n-2,n-1) - n*h).
```

The degree-`d−1` contribution is the kernel of the **multiplication-induced** map `B_{d−1} → Hom(B₁,B_d)`, not the kernel of an arbitrary matrix of the same size.

The equality case `s = binomial(d+n,n)` is separated in the source. It reports

```text
ν(I) = binomial(d+n,n-1),
type(A) = binomial(d+n-1,n-1).
```

In that case `I_d=0` and the generators begin in degree `d+1`. The experiment therefore branches explicitly rather than silently applying the strict-case setup.

The experiment specializes `k` to `QQ` and every point to the affine chart

```text
P_i = (1,a_i1,…,a_in),  with all a_ij integral and between -9 and 9.
```

Because `X₀(P_i)=1` at every reduced point, `X₀` is a non-zero-divisor: if `X₀f` vanishes at all listed points, then `f` does too.

## Exact construction and matrix orientation

A degree-`t` monomial is encoded by an exponent tuple `(e₀,…,e_n)` with total `t`. Tuples are recursively ordered by increasing first coordinate. Every case stores the complete `R_t` and `S_t=QQ[X₁,…,X_n]_t` bases through degree `d+1`.

### Evaluation and generic position

`E_t` has points as rows and degree-`t` monomials as columns:

```text
(E_t)[i,e] = P_i^e.
```

Coefficient vectors are columns, so `I_t = ker(E_t)`. For every retained case the script checks, for each `0 ≤ t ≤ d+1`,

```text
rank(E_t) = min(binomial(t+n,n),s).
```

This finite check really gives the all-degree Hilbert-function condition for the listed witness. Since `rank(E_d)=s`, degree `d` interpolation is surjective. For any `t≥d`, multiplication by `X₀^(t-d)` preserves all evaluations because `X₀(P_i)=1`; hence `E_t` is also surjective. Degrees below `d` were checked individually. Degree `d+1` was additionally materialized and checked as requested.

### Actual `R₁I_d` shadow

For every `j=0,…,n`, the code constructs the sparse `0–1` coordinate-multiplication matrix

```text
M_j : R_d → R_{d+1},   X^e ↦ X_j X^e
```

by incrementing exponent `j`. If the columns of `K_d` are a basis of `ker(E_d)`, the shadow matrix is the literal concatenation

```text
[M_0 K_d | M_1 K_d | … | M_n K_d].
```

The certificate checks both `E_{d+1} shadow = 0` and containment in the independently dimension-checked kernel `I_{d+1}`. Its rank is then compared with

```text
min((n+1) dim(I_d), dim(I_{d+1})).
```

Thus no free matrix with merely matching dimensions substitutes for polynomial multiplication.

### Actual Artinian quotient and full socle

Set `S=QQ[X₁,…,X_n]`. For every `t≤d+1`, `J_t` is formed by projecting every coefficient vector in `I_t` onto the monomials with `X₀` exponent zero. This is the degree-`t` image of `(I+(X₀))/(X₀)`, not division by `X₀`.

If the columns of a matrix `J` span `J_t`, the rows of

```text
Q_t = right_kernel_matrix(J^T)
```

annihilate `J_t`. Exact rank-nullity checks certify `ker(Q_t)=col(J)`, so `Q_t` gives quotient coordinates for `B_t=S_t/J_t`. The computation also directly verifies `J_{d+1}=S_{d+1}`, hence `B_{d+1}=0`.

For every degree `0≤t≤d`, and every `i=1,…,n`, the script builds actual multiplication `P_i:S_t→S_{t+1}` and stacks

```text
T_t = [Q_{t+1}P_1; …; Q_{t+1}P_n].
```

The socle dimension in `B_t` is

```text
nullity(T_t) - dim(J_t).
```

Every reported kernel representative is checked under **all** `X₁,…,X_n`: each product must lie in the actual next reduction space `J_{t+1}`. This was done in every degree, not only in degree `d−1`. The results confirm no lower socle, the predicted degree-`d−1` contribution, and the whole `h`-dimensional `B_d` as top socle.

## Independent exact checks

Sage constructs the matrices and kernel bases over `QQ`. A separate implementation using only Python’s `fractions.Fraction` then performs Gauss–Jordan elimination and direct matrix multiplication. For every relevant matrix it independently checks:

- evaluation ranks;
- kernel-basis equations and completeness by rank-nullity;
- `E_{d+1} shadow = 0` and shadow containment;
- `Q_t J_t = 0`, ranks of `Q_t` and `J_t`, and consequently `ker(Q_t)=J_t`;
- stacked socle-kernel equations and completeness; and
- containment of every variable product of every socle-kernel vector in `J_{t+1}`.

This is independent arithmetic code, not a second wrapper around the Sage rank method. It does not constitute an independent theorem prover.

The JSON records the explicit point witnesses and all monomial bases, so every evaluation and multiplication matrix is reproducible. It additionally stores full entries for `I_d` bases, shadows, `J_d` bases, quotient coordinates, degree-`d−1` socle maps and their kernels. Other matrices carry dimensions, two independently agreeing ranks, and a SHA-256 digest of canonical rational entries.

## Results

`r/q` in the shadow column means computed rank `r` and maximal-rank target `q`. `σ_{d−1}` is the degree-`d−1` socle dimension.

| n | s | d | equality threshold | dim `I_d` | dim `I_{d+1}` | shadow | `ν(I)` | h | `σ_{d−1}` | type |
|---:|---:|---:|:---:|---:|---:|:---:|---:|---:|---:|---:|
| 2 | 4 | 2 | no | 2 | 6 | 6/6 | 2 | 1 | 0 | 1 |
| 2 | 5 | 2 | no | 1 | 5 | 3/3 | 3 | 2 | 0 | 2 |
| 2 | 6 | 2 | yes | 0 | 4 | 0/0 | 4 | 3 | 0 | 3 |
| 2 | 7 | 3 | no | 3 | 8 | 8/8 | 3 | 1 | 1 | 2 |
| 2 | 8 | 3 | no | 2 | 7 | 6/6 | 3 | 2 | 0 | 2 |
| 2 | 9 | 3 | no | 1 | 6 | 3/3 | 4 | 3 | 0 | 3 |
| 2 | 10 | 3 | yes | 0 | 5 | 0/0 | 5 | 4 | 0 | 4 |
| 3 | 5 | 2 | no | 5 | 15 | 15/15 | 5 | 1 | 0 | 1 |
| 3 | 6 | 2 | no | 4 | 14 | 14/14 | 4 | 2 | 0 | 2 |
| 3 | 7 | 2 | no | 3 | 13 | 12/12 | 4 | 3 | 0 | 3 |
| 3 | 8 | 2 | no | 2 | 12 | 8/8 | 6 | 4 | 0 | 4 |
| 3 | 9 | 2 | no | 1 | 11 | 4/4 | 8 | 5 | 0 | 5 |
| 3 | 10 | 2 | yes | 0 | 10 | 0/0 | 10 | 6 | 0 | 6 |
| 3 | 11 | 3 | no | 9 | 24 | 24/24 | 9 | 1 | 3 | 4 |
| 3 | 12 | 3 | no | 8 | 23 | 23/23 | 8 | 2 | 0 | 2 |
| 3 | 13 | 3 | no | 7 | 22 | 22/22 | 7 | 3 | 0 | 3 |
| 3 | 14 | 3 | no | 6 | 21 | 21/21 | 6 | 4 | 0 | 4 |
| 3 | 15 | 3 | no | 5 | 20 | 20/20 | 5 | 5 | 0 | 5 |

The threshold rows agree with the source’s historical values:

- `(n,s,d)=(2,6,2)`: `ν=4`, type `3`;
- `(2,10,3)`: `ν=5`, type `4`;
- `(3,10,2)`: `ν=10`, type `6`.

As a small hand-readable boundary check, the first row has evaluation ranks `1,3,4,4` in degrees `0,1,2,3`; `dim I_2=2`, `dim I_3=6`, and the six literal coordinate products span all of `I_3`. Its Artinian Hilbert function is `(1,2,1,0)`, with no degree-1 socle and one-dimensional top socle. For `(n,s)=(3,11)`, the Artinian Hilbert function is `(1,3,6,1,0)`; the simultaneous degree-2 kernel has dimension `3`, and together with the one-dimensional top piece gives type `4`.

## Explicit witnesses and search accounting

The complete ordered lists are in `cases[*].points_projective_affine_chart` of the results JSON. They are also repeated in each case’s `search.all_attempts`, so the retained witness can be compared with every attempted candidate. Examples:

```text
(n,s)=(2,4):
(1,4,6), (1,-9,4), (1,7,6), (1,-2,-8)

(n,s)=(3,5):
(1,-6,-7,9), (1,9,5,-3), (1,-5,-1,-1),
(1,6,-2,-3), (1,-1,0,-9)

(n,s)=(3,11):
(1,3,-5,0), (1,3,5,6), (1,-8,-6,-8), (1,3,-9,7),
(1,5,-2,8), (1,-5,6,0), (1,-7,-2,-2), (1,-5,0,5),
(1,0,7,-5), (1,-8,4,-1), (1,9,-8,1)
```

Candidates were generated deterministically by Python `random.Random` with seed `19,840,000 + 100n + s`, integer coordinates in `[-9,9]`, and duplicate affine tuples rejected. The bound was 50 attempts per case. There were **18 attempts total, one per case, and zero failed attempts**. This absence of rejected candidates is recorded rather than hidden; it does not turn deterministic sampling into a proof about untested configurations. Every seed, draw count, attempted point list, success flag, and diagnostic is retained in the JSON.

## Software, documentation, commands, and timings

Availability was established rather than assumed:

```text
sagedoc: /home/exedev/bin/sagedoc
SAGEDOC_PYTHON: /opt/sage-10.9/bin/python
Sage: 10.9
Python: 3.14.7 (conda-forge build)
field: Rational Field (QQ)
```

The exact case-sensitive public-export lookup was:

```bash
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc matrix \
  > Proofs/Sorry/Mining/Graphs/round3-sagedoc.json
```

It resolves `matrix` to the public `sage.all` export `sage.matrix.constructor.matrix`, signature `matrix(*args, **kwds)`, source `sage/matrix/constructor.pyx`. The complete docstring is retained in the JSON. This documentation establishes the API lookup only; execution evidence comes from the experiment and its log.

The experiment command was:

```bash
/opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Graphs/round3_experiment.py \
  > Proofs/Sorry/Mining/Graphs/round3-experiment.log 2>&1
```

The writer run took `0.9912049150443636` seconds; the successful integrated run retained in the current JSON/log took `1.0139621349517256` seconds total. Per-case times, the exact interpreter identity, platform, bounds, all certificates, and the independent-check results are retained in the result JSON. The log records all 18 summary rows and `all_cases_passed: true`.

## Limits

- The tested field is `QQ`; this does not establish an every-characteristic statement.
- The ranges stop at `n=3,s=15`; no extrapolation is made.
- A witness in the generic-`s`-position Hilbert-function locus need not represent every configuration in that locus.
- The experiment does not establish a Zariski-open or generic bridge, even though the 1984 source explains why a suitable witness is useful for its generic conjectures.
- Generator counts use the source-reported valid generator degrees, with the equality branch separated; the code additionally verifies the Artinian truncation `J_{d+1}=S_{d+1}`.
- Historical source status is not present-day research status.
