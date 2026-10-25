# Exact experiments for the monomial graphs `G_n(d)`

## Scope and source

This directory tests the graph and set-counting claims in arXiv:2010.11112v2
(14 March 2021), using the downloaded `main.tex` as the primary source.  It does
not contain a proof of any infinite conjecture.

The source defines `G_n(d)` on the degree-`d` monomials in `n` labeled
variables.  Here a vertex is represented by its exponent tuple

```text
(x_1 exponent, ..., x_n exponent), each exponent >= 0, sum = d.
```

Two **distinct** tuples are adjacent exactly when their Manhattan (`L1`)
distance is 2.  The source's original condition is that their monomial lcm has
degree `d+1`.  For two tuples of equal coordinate sum `d`,

```text
sum_i max(u_i,v_i) = d + (1/2) sum_i |u_i-v_i|,
```

so these conditions are equivalent.  The program checks that equivalence on
every generated pair.  Every vertex remains labeled: `a_n(d)` below counts all
maximum independent vertex subsets and is **not** divided by coordinate
permutations or graph automorphisms.

The bounded computations address these source statements separately:

* Howroyd's conjecture: from `d=9`, `a_3(d)` should repeat `1,27,27`.
* Eventual uniqueness at sufficiently large multiples of `n`.
* Eventual `n`-periodicity of `a_n(d)`.
* `i_n(d) = gamma_n(d)`, where `i` is independent domination and `gamma` is
  ordinary (closed-neighborhood) domination.
* Wagon's conjectured
  `gamma_3(d) = floor((d^2+7d-23)/14)` for `d >= 14`.  The source contains a
  stray TeX character between `=` and `\left\lfloor`; the intended floor is
  clear from the displayed formula.

The final two statements are not the same as domination perfection.  The source
itself gives a six-vertex induced subgraph with unequal domination invariants;
that example is checked independently below.

## Environment and reproduction

The generated JSON records the interpreter, Sage release, exact `sagedoc`
envelope, probed method signatures, bounds, witnesses, state counts, and elapsed
times.  The recorded run used:

* `/opt/sage-10.9/bin/python` (resolved executable
  `/opt/sage-10.9/bin/python3.14`), Python 3.14.7;
* SageMath 10.9;
* `sage.graphs.graph.Graph`.

`sagedoc` requires its interpreter explicitly.  The exact, case-sensitive
public `sage.all` lookup was:

```bash
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Graph
```

It returned mode `exact`, one match, and the public class
`sage.graphs.graph.Graph`.  With the same interpreter, the probes found:

```text
Graph.independent_set(self, algorithm='Cliquer', value_only=False,
                      reduction_rules=True, solver=None, verbose=0, ...)
Graph.dominating_set(g, k=1, independent=False, total=False,
                     connected=False, value_only=False, solver=None, ...)
```

A duplicate Sage construction of `G_3(3)` had 10 vertices, 18 edges, no loops,
and was undirected.  Sage's Cliquer probe returned an independent set of size 4;
the default domination probe returned a set of size 3.  These calls are API and
construction cross-checks only.  **No Sage optimizer supplies any count in the
results.**

Reproduce the complete artifact from the repository root with:

```bash
export SAGEDOC_PYTHON=/opt/sage-10.9/bin/python
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/Graphs/experiment.py
```

This overwrites `experiment-results.json`.  The recorded run took only several
seconds; elapsed fields are diagnostic and will vary by machine.

## Exact algorithms and validation

### Maximum independent sets

For a current vertex mask `S`, the elementary recursive solver chooses a vertex
`v` and partitions all independent sets into two disjoint classes:

1. omit `v`, and recurse on `S - {v}`;
2. include `v`, and recurse on `S - N[v]`, adding one to the size.

It keeps the branch with larger optimum size and adds the two counts if their
optimum sizes tie.  This is a complete count, not a search for one optimizer
witness.  Isolated vertices and connected components are exact reductions;
memoization and a maximum-current-degree branch choice only improve runtime.
The JSON preserves one maximum set and the recursion/cache diagnostics for each
case.

A deliberately separate checker examines **every one of the `2^|V|` subsets**
and directly rejects subsets containing an edge.  It was run on every requested
MIS graph having at most 15 vertices:

```text
n=3, d=0..4; n=4, d=0..2; n=5, d=0..2.
```

Every independently obtained `(alpha, a_n(d))` pair agreed with the recursive
solver.  The 15-vertex checks each enumerate 32,768 subsets.

### Domination

For each `1 <= n <= 4` and `0 <= d <= 4`, the program enumerates all vertex
combinations in increasing cardinality.  It tests whether the union of their
closed neighborhoods is the entire graph.  For independent domination it also
rejects every candidate containing an edge.  Exhausting every smaller
cardinality certifies both minima; the code also counts all minimum sets and
retains a representative of each kind.

### Construction checks

For every case, the following all passed:

* `|V(G_n(d))| = binomial(d+n-1,n-1)`;
* every edge relation is loopless and symmetric;
* the `L1=2` and `sum(max)=d+1` predicates agree for every pair.

The generators enumerate labeled weak compositions directly, so there is no
isomorphism filtering, hidden connectivity restriction, or accidental quotient.

## Certified results

### Independence numbers and counts of all maximum sets

| `n` | `d` range | `alpha_n(d)` | `a_n(d)` |
|---:|:---|:---|:---|
| 3 | 0..11 | 1, 1, 3, 4, 6, 7, 10, 12, 15, 19, 22, 26 | 1, 3, 1, 1, 1, 27, 2, 28, 32, 1, 27, 27 |
| 4 | 0..5 | 1, 1, 4, 5, 11, 14 | 1, 4, 1, 80, 1, 944 |
| 5 | 0..3 | 1, 1, 5, 7 | 1, 5, 1, 705 |

The computed `alpha_3(d)` agrees with the paper's
`ceil((d+2)(d+1)/6)` for `d=0..11` **except the source's explicitly excluded
`d=2,4` cases**, where the actual values are `3,6`. The values at `d=9,10,11` are
exactly Howroyd's proposed base period `1,27,27`; this verifies those three
finite instances only.  The `n=4` and `n=5` maximum-set counts reproduce the
paper's displayed prefixes over the tested bounds.  In particular, the two
maximum independent sets at `(n,d)=(3,6)` are recovered rather than incorrectly
forcing uniqueness there.

### A source indexing error in `alpha_5`

The source says that `{alpha_5(d)}_{d>=0}` begins

```text
1, 5, 7, 16, 26, ...
```

but `G_5(1)=K_5`, so `alpha_5(1)=1`, not 5.  Exact enumeration gives the
correct bounded prefix for `d=0..3`:

```text
alpha_5(d) = 1, 1, 5, 7.
```

Thus the displayed source list cannot be indexed from `d=0` as stated: it
omits or misindexes one of the two initial `1` values. The display does not
identify which of those indistinguishable entries was omitted.
The JSON records the source text and computed correction separately; the
program does not silently rewrite the source indexing.

### Domination and independent domination

Every tested pair satisfies `gamma_n(d)=i_n(d)`:

| `n` | values for `d=0,1,2,3,4` |
|---:|:---|
| 1 | 1, 1, 1, 1, 1 |
| 2 | 1, 1, 1, 2, 2 |
| 3 | 1, 1, 2, 3, 3 |
| 4 | 1, 1, 2, 4, 6 |

This is an exhaustive finite check over the stated rectangle, not evidence that
all larger parameters are settled.  In particular, no `d>=14` case was run, so
this experiment does not test Wagon's formula.

### The paper's induced domination-perfectness counterexample

Interpreting the doubled comma in the source list as a typographical separator,
the six exponent tuples in source order are

```text
0: (3,0,1)   1: (2,2,0)   2: (2,1,1)
3: (1,1,2)   4: (1,0,3)   5: (0,2,2).
```

The induced graph's complete edge list (index pairs) is

```text
(0,2), (1,2), (2,3), (3,4), (3,5).
```

Complete six-vertex enumeration verifies `gamma=2` and `i=3`.  All optimum
sets are:

```text
minimum dominating:
  {(2,1,1), (1,1,2)}

minimum independent dominating:
  {(3,0,1), (2,2,0), (1,1,2)}
  {(2,1,1), (1,0,3), (0,2,2)}
```

This verifies the source witness while keeping it logically separate from the
bounded agreement `gamma_n(d)=i_n(d)` for each whole graph `G_n(d)` above.

## Limits of the evidence

The experiment is exhaustive exactly on these ranges:

* maximum independent-set counts: `n=3,d=0..11`, `n=4,d=0..5`, and
  `n=5,d=0..3`;
* domination and independent domination: `n=1..4,d=0..4`;
* direct all-subsets MIS cross-checks: requested graphs with at most 15 vertices;
* the specified six-vertex induced counterexample.

No finite prefix proves eventual periodicity, eventual uniqueness, the universal
identity `i_n(d)=gamma_n(d)`, or Wagon's formula.  Cases outside the displayed
bounds are untested, not negative results.  Detailed representative witnesses,
edge and vertex totals, counts of optimum sets, runtimes, and diagnostics are in
`experiment-results.json`.
