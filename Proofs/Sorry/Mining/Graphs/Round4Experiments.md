# Round 4 finite-projective experiments

## Status and scope

This round supplies exact, bounded computational evidence for the projective
finite-field coverage issue identified in `Round3Review.md`.  It does **not**
change `GGR1984.lean`, prove one of its admissions, prove generic openness, or
establish a universal projective/chart equivalence.  Every positive statement
below concerns the explicitly listed point set.  Stabilization of a Hilbert
function is justified separately; the other matrix and socle assertions are
bounded to the recorded degrees.

The executable certificate is `round4_experiment.py`; its complete structured
output is `round4-experiment-results.json`, and its concise stdout is
`round4-experiment.log`.  The run is deterministic and uses no random search.

## Tooling and reproducibility

Availability was established rather than assumed:

- Sage Python: `/opt/sage-10.9/bin/python`
- interpreter: Python 3.14.7 packaged by conda-forge
- SageMath: 10.9
- `sagedoc`: `/home/exedev/bin/sagedoc`
- explicit documentation interpreter: `SAGEDOC_PYTHON=/opt/sage-10.9/bin/python`

`round4-sagedoc.json` retains exact public-`sage.all` documentation hits for
`GF`, `PolynomialRing`, `FractionField`, and `matrix`.  Documentation is not
treated as execution evidence.

Reproduction commands from the repository root are:

```bash
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc GF
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc PolynomialRing
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc FractionField
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc matrix

/opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Graphs/round4_experiment.py \
  > Proofs/Sorry/Mining/Graphs/round4-experiment.log 2>&1
```

The retained integrated run completed in 1.3674985339748673 seconds with every assertion passing.
The output records the exact interpreter identity, platform, fields, bounds,
commands, elapsed time, and diagnostics.

## Matrix model and checks

For `n+1` homogeneous variables, degree-`e` monomials are recorded as exponent
tuples `(a0,...,an)` with sum `e`, recursively ordered by increasing `a0`.
The experiment constructs, rather than dimensionally simulates:

1. the homogeneous evaluation matrix `E_e`, with points as rows and monomials
   as columns;
2. the actual ideal piece `I_e = ker(E_e)`, with coefficient vectors as
   columns;
3. every coordinate multiplication matrix `X_i : R_e -> R_(e+1)`;
4. the actual shadow `R_1 I_e = sum_i X_i I_e`;
5. when a coordinate is nonzero at every point, the actual reduction relations
   `I_e + X_0 R_(e-1)`;
6. the simultaneous socle kernel: a class is retained only if **every** variable
   product vanishes in the next reduction quotient.

Every Sage rank is recomputed by a local exact Gauss--Jordan implementation.
Kernel equations, rank-nullity completeness, shadow containment, quotient
kernels, and all-variable socle products are checked directly.  This second
elimination algorithm is independent of `matrix.rank`, while using the same
exact Sage field elements; it is not claimed to be a second arithmetic backend.

The global bounds are evaluation and reduction degrees 0 through 5, shadow
source degrees 0 through 4, and socle degrees 0 through 4.  Evaluation ranks in
these degrees are explicit finite evidence.  For generic position of a retained
point set, an all-degree stabilization argument is also available: if degree
`d` evaluation is onto, take each degree-`d` interpolation form for a point
`P_j`, choose any coordinate nonzero at `P_j`, and multiply.  This gives the
same evaluation basis vector in degree `d+1`; induction preserves surjectivity.
Together with the explicitly checked lower degrees, this verifies the Hilbert
function in every degree for that particular configuration.

## Required case: all points of P¹(F₂)

The homogeneous representatives are presented in the requested order

```text
(1,0), (0,1), (1,1).
```

All three nonzero F₂-linear forms were enumerated:

| coefficients of `a v0 + b v1` | values on the three points | zero point |
|---|---|---|
| `(0,1)` | `(0,1,1)` | `(1,0)` |
| `(1,0)` | `(1,0,1)` | `(0,1)` |
| `(1,1)` | `(1,1,0)` | `(1,1)` |

Thus there is no F₂-linear form nonzero on all three points.  In particular,
no single F₂-rational affine chart contains this configuration, exactly as the
Round 3 review warned.

### Rational-function normalization

To avoid overloading the graded degree, the program names the transcendental
parameter `z`.  Over `F₂(z)` it uses

```text
L = v0 + z v1,
(v0,v1) |-> (L,v1),
a = v1/L.
```

The three affine coordinates are exactly

```text
0, 1/z, 1/(z+1).
```

All three `L` values are nonzero rational functions and the normalized points
are pairwise distinct.  The coordinate-change matrix is triangular with
determinant 1.  At degree `e`, normalization only adds invertible row factors
`L(P)^(-e)`, so equality of ranks is expected; the program nevertheless builds
and ranks both evaluation matrices independently in every tested degree.

| degree `e` | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| homogeneous rank over F₂ | 1 | 2 | 3 | 3 | 3 | 3 |
| normalized rank over F₂(z) | 1 | 2 | 3 | 3 | 3 | 3 |

Hence this point set has the generic-position Hilbert function with
`n=1, s=3, d=2`, including the all-degree stabilization argument above.

### Generator number and type: the answer is 1, not 3

At the threshold `s = choose(d+n,n) = choose(3,1) = 3`, both models compute

```text
dim I_2 = 0,
dim I_3 = 1,
dim(R_1 I_2) = 0,
generatorCount = 0 + (1-0) = 1.
```

The actual degree-three kernel is checked to equal the column span of

```text
X0 X1 (X0+X1) = X0 X1² + X0² X1.
```

In the recorded degree-three basis
`[(0,3),(1,2),(2,1),(3,0)]`, its coefficient column is `(0,1,1,0)^T`.
It evaluates to zero at all three points and spans the complete kernel.  Thus
the apparent “3 generators?” possibility is rejected by an explicit ideal
certificate.  The historical threshold formula agrees:

```text
ν = choose(d+n,n-1) = choose(3,0) = 1.
```

For the normalized chart the exact reduction Hilbert dimensions in degrees
0 through 5 are `(1,1,1,0,0,0)`.  The simultaneous socle dimensions in degrees
0 through 4 are `(0,0,1,0,0)`.  The definition used in `GGR1984.lean` therefore
gives

```text
dim B_d + dim Soc(B)_(d-1) = 1 + 0 = 1,
```

matching `choose(d+n-1,n-1) = choose(2,0) = 1`.  The degree-two top reduction
piece is also explicitly killed by every variable; the calculation is not a
free matrix chosen only to have the desired dimension.

## P²(F₂): all seven points and all six-point subsets

The script generates all seven canonical representatives (first nonzero
coordinate equal to 1):

```text
(0,0,1), (0,1,0), (0,1,1),
(1,0,0), (1,0,1), (1,1,0), (1,1,1).
```

All seven nonzero F₂-linear forms are checked and none is nonzero on all seven
points.  A generic rational-function chart is then constructed with
`L=v0+z v1+z² v2`; every listed `L(P)` is a nonzero polynomial, and the
triangular coordinate change again has determinant 1.

For all seven points the homogeneous and normalized Hilbert ranks are

```text
(1,3,6,7,7,7) in degrees 0,...,5.
```

Here `d=3`, `dim I_3=3`, `dim I_4=8`, and the actual degree-three shadow has
rank 8.  Thus both homogeneous and normalized computations give
`generatorCount=3`.  The normalized reduction dimensions are
`(1,2,3,1,0,0)`, its socle dimensions through degree four are `(0,0,1,1,0)`,
and the computed point type is `1+1=2`, matching the recorded strict-case
formula for this witness.

For the requested threshold `n=2, s=6, d=2`, every one of the seven possible
six-point subsets was screened by its actual 6-by-6 degree-two evaluation
matrix.  All seven have exact rank 6, so all seven are in generic position by
the stabilization argument.  The experiment fully analyzes the deterministic
first subset, obtained by omitting index 0, `(0,0,1)`.

For this six-point witness, both homogeneous and normalized computations give

```text
dim I_2 = 0,
dim I_3 = 4,
dim(R_1 I_2) = 0,
generatorCount = 4 = choose(4,1).
```

The normalized reduction dimensions are `(1,2,3,0,0,0)` and simultaneous
socle dimensions are `(0,0,3,0,0)`.  The Lean point-type expression is
`dim B_2 + dim Soc(B)_1 = 3+0=3`, matching the threshold value
`choose(3,1)=3`.  Finding all seven subsets generic is a result of this bounded
enumeration, not a claim about arbitrary six-point configurations or fields.
Had no subset passed, the program would have retained that as a bounded negative
outcome rather than treating it as software failure.

## Additional cheap boundary case: all points of P¹(F₃)

All four points of `P¹(F₃)` were also tested.  No F₃-linear form is nonzero on
all four.  Their homogeneous and `F₃(z)`-normalized ranks are
`(1,2,3,4,4,4)`.  With `n=1,s=4,d=3`, the actual computations in both models
give one degree-four generator and `generatorCount=1`; the normalized reduction
has type 1.  This is another explicit boundary witness, not evidence for every
finite field.

## Explicit `d=1` threshold boundary witnesses

The continuation adds the requested smallest positive cutoff, where the type
expression reads the degree-zero socle and therefore exercises an edge case not
covered by the earlier `d>=2` examples.

For `n=2,s=3,d=1`, the points are the three coordinate points

```text
(1,0,0), (0,1,0), (0,0,1) in P²(F₂).
```

Unlike the full finite projective spaces above, this subset does have an
F₂-linear form nonzero everywhere: `v0+v1+v2`.  The program records the complete
linear-form enumeration.  For consistency with the other comparisons, it also
performs the deterministic rational-function normalization
`L=v0+z v1+z² v2` over `F₂(z)`.  The normalized affine points are
`(0,0)`, `(1/z,0)`, and `(0,1/z²)`.

The homogeneous and normalized Hilbert ranks agree in degrees 0 through 5:

```text
(1,3,3,3,3,3).
```

The actual ideal and shadow calculation at the threshold is

```text
dim I_1 = 0,
dim I_2 = 3,
dim(R_1 I_1) = 0,
generatorCount = 0 + (3-0) = 3 = choose(3,1).
```

The normalized reduction dimensions are `(1,2,0,0,0,0)`.  Its simultaneous
socle dimensions through degree four are `(0,2,0,0,0)`.  In particular, the
program constructs the product maps from the one-dimensional constants and
checks that their common ambient kernel is exactly the degree-zero relation
space, so `Soc(B)_0=0`; this is not inferred from the expected formula.  It
then obtains

```text
dim B_1 + dim Soc(B)_0 = 2 + 0 = 2 = choose(2,1).
```

As an additional cheap edge check, the two coordinate points `(1,0),(0,1)` in
`P¹(F₂)` are analyzed in the same way.  They have ranks `(1,2,2,2,2,2)`, one
quadratic generator, reduction dimensions `(1,1,0,0,0,0)`, and socle dimensions
`(0,1,0,0,0)`.  Thus `Soc(B)_0=0`, `generatorCount=1`, and type `=1` for this
`n=1,s=2,d=1` threshold witness.

## Compact comparison

| configuration | `(n,s,d)` | `dim I_d` | `dim I_(d+1)` | shadow rank | homogeneous `generatorCount` | normalized `generatorCount` | normalized type |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 coordinate points in `P²(F₂)` | `(2,3,1)` | 0 | 3 | 0 | 3 | 3 | 2 |
| 2 coordinate points in `P¹(F₂)` | `(1,2,1)` | 0 | 1 | 0 | 1 | 1 | 1 |
| all `P¹(F₂)` | `(1,3,2)` | 0 | 1 | 0 | 1 | 1 | 1 |
| all `P²(F₂)` | `(2,7,3)` | 3 | 8 | 8 | 3 | 3 | 2 |
| selected 6 of `P²(F₂)` | `(2,6,2)` | 0 | 4 | 0 | 4 | 4 | 3 |
| all `P¹(F₃)` | `(1,4,3)` | 0 | 1 | 0 | 1 | 1 | 1 |

The agreement is computed from actual ideals and multiplication maps on both
sides.  It is compatible with coordinate/scaling invariance, but these finite
checks are not promoted to a formal or universal bridge theorem.

## Remaining frontier

The experiment directly confirms the finite-field fixed-chart obstruction and
shows that a rational-function extension supplies a regular chart for these
examples. The experiment itself supplies neither a Lean model nor a universal
proof of descent, invariant preservation, generic-open equivalence, or
source-to-specialization equivalence. Round4 separately adds the full-projective
threshold model in `GGR1984Projective.lean`; its exact coverage verdict and
remaining admitted proof obligations are recorded in `Round4Lean.md` and
`Round4Review.md`. The generic-open claims remain outside this bounded threshold
experiment and remain blocked. This updates the round3 frontier rather than
claiming that bounded calculations discharge it.
