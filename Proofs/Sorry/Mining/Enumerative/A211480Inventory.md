# OEIS A211480 conjecture inventory

## 1. Source identity, scope, and reading record

This inventory concerns **OEIS A211480**, not a paper and not a claim selected
from the literature.  The sole primary source for the inventory is the
canonical OEIS internal page:

- identifier: `A211480`;
- internal revision: **#44, Jun 10 2023 08:09:08**;
- pinned HTML:
  `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792909197239-5e8c4ad.html`;
- immutable input SHA-256:
  **`72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f`**;
- retained size: 12,675 bytes in 261 lines;
- source type: **canonical OEIS internal record, not a paper**.

The entire pinned HTML was read from `<!DOCTYPE ...>` through `</html>`, not
only searched for keywords.  The mathematical record runs from `%I` through
`%E`; the rest is OEIS page chrome.  This inventory covers every `%C` and `%F`
entry that the source explicitly labels as a conjecture.  It does not choose a
new paper or import a claim from a different source.

The record gives corrected offset

```text
%O 0,2
%E Offset corrected by _Robert Israel_, Jun 09 2023
```

so its displayed terms are read as `a(0),a(1),...`, beginning

```text
0, 3, 8, 16, 27, 40, 56, 75, 96, 120, ...
```

The second offset component says that the first term with absolute value
greater than 1 is the second listed term.  It does not change the first
component back to 1.  This correction is consequential: two formulas still
encode the old one-place indexing.

## 2. Definition and literal data

The `%N` field defines

> Number of ordered triples (w,x,y) with all terms in {-n,...,0,...,n} and
> w + 2x + 3y = 1.

Thus, for every natural number `n` including zero,

\[
a(n)=\#\{(w,x,y)\in\mathbb Z^3:-n\leq w,x,y\leq n,
                    \ w+2x+3y=1\}.
\]

The triples are **ordered** and signed.  There is no quotient by permutations.
At `n=0` there is no solution.  At `n=1` the three solutions, in `(w,x,y)`
order, are

```text
(0,-1,1), (1,0,0), (-1,1,0).
```

Every source term printed across `%S`, `%T`, and `%U` is:

```text
0,3,8,16,27,40,56,75,96,120,147,176,208,243,280,320,363,408,456,507,
560,616,675,736,800,867,936,1008,1083,1160,1240,1323,1408,1496,1587,
1680,1776,1875,1976,2080,2187,2296,2408,2523,2640,2760,2883
```

These are the 47 terms `a(0)` through `a(46)`.  The executable checks every
one against direct signed-triple enumeration.  (The pinned record's separate
linked b-file is not another conjecture and was not used as an oracle.)

For Beck's comment, “partitions ... into 3 parts” is read in the standard
OEIS/partition sense: unordered partitions into **exactly three positive
parts**.  The independent enumerator represents each once as
`1 <= p <= q <= r`.  It is not a composition count, does not permit zero
parts, and does not count permutations.  In particular, the partitions of 6
into three parts are exactly

```text
(1,1,4), (1,2,3), (2,2,2).
```

## 3. Complete conjecture inventory

### A211480-C1 — Beck partition interpretation (`%C`)

**Literal source statement (retained unmodified):**

> Conjecture: Number of partitions of 4n+2 into 3 parts. - _George Beck_,
> Mar 23 2023

**Faithful quantified reading:** for every `n in NN`, the source's signed
ordered-triple count `a(n)` equals the number of nondecreasing positive triples
`(p,q,r)` with `p+q+r=4*n+2`.

**Source status:** explicitly conjectural.  Revision 44 supplies no proof and
no exceptions.

**Executable status:** **agrees for every `0 <= n <= 100`** under the corrected
offset and the object conventions above.  At `n=0`, both sets are empty; at
`n=1`, both counts are 3.  This finite agreement is not a universal proof.

### A211480-C2 — Barker generating function (`%F`)

The source brackets Barker's two lines by “Conjectures ... (Start)” and
“(End),” so both are inventoried separately.

**Literal source statement (retained unmodified):**

> G.f.: x^2*(3 + 2*x + 3*x^2) / ((1 - x)^3*(1 + x + x^2)).

Under the corrected offset, an ordinary generating function for `a(n)` would
mean `sum(a(n)*x^n, n>=0)`.

**Executable status:** **false as written for the corrected offset**.  The
exact Sage rational-series coefficients begin

```text
0, 0, 3, 8, 16, 27, 40, 56, 75, 96, 120, 147, ...
```

whereas the source sequence begins `0,3,8,...`.  Increasing-index comparison
makes `n=1` the smallest counterexample: `[x^1]G=0 != a(1)=3`.  On the tested
range, `[x^(n+1)]G=a(n)` for every `0 <= n <= 100`; hence the literal formula
has a one-place shift.  Dividing the printed function by `x`, equivalently
replacing its leading `x^2` by `x`, matches `a(0)..a(100)`.  That replacement
is a **reader-proposed repair**, not the retained source conjecture.

### A211480-C3 — Barker recurrence (`%F`)

**Literal source statement (retained unmodified):**

> a(n) = 2*a(n-1) - a(n-2) + a(n-3) - 2*a(n-4) + a(n-5) for n>=5.

The domain `n>=5` is legal with the corrected offset: every referenced index
is then a natural-number sequence index, including `a(0)` when `n=5`.

**Executable status:** **agrees for every `5 <= n <= 100`** with independently
enumerated source counts.  The generating function's one-place displacement
does not by itself falsify this homogeneous recurrence: shifting a sequence
preserves the same constant-coefficient relation.  Bounded agreement is not a
proof for all `n>=5`.

### A211480-C4 — Etienne's compound two-expression formula (`%F`)

**Literal source statement (retained unmodified in full):**

> Conjecture: a(n) =
> (8*floor(n/3)*(2*n-3*floor(n/3)-1)+3*(1-(-1)^(n+2-floor((n+2)/3))))/2
> = floor((2*n-1)^2/3). - _Luce ETIENNE_, May 25 2017

This is one compound conjecture asserting equality of `a(n)`, the first
parity/floor expression, and the final floor expression.  Neither displayed
expression is silently changed before testing.

**Executable status:** **false as written for the corrected offset**.  Both
printed expressions give 0 at `n=1`, while direct enumeration gives `a(1)=3`.
The increasing search from `n=0` makes this the smallest counterexample.  The
first expression was evaluated independently rather than assumed equal to the
second.  In `0 <= n <= 100`, the two printed expressions agree with each
other; for every `1 <= n <= 100`, each equals `a(n-1)`.  Thus the experiment
finds the same one-place stale indexing in **both** expressions.  This finite
pattern does not prove their mutual equality outside the tested range.

The reader-shifted comparison

\[
\left\lfloor\frac{(2n+1)^2}{3}\right\rfloor
\]

agrees with direct `a(n)` enumeration and the independent Beck partition count
for every `0 <= n <= 100`.  It is a corrected comparison candidate, not the
literal Etienne conjecture in revision 44 and not established universally by
the experiment.

## 4. Exact status table

| ID | source modality | literal status from the exact run |
|---|---|---|
| A211480-C1 Beck partitions | `%C` “Conjecture” | no mismatch for `n=0..100`; unproved beyond the bound |
| A211480-C2 Barker GF | inside `%F` “Conjectures” block | **refuted at smallest tested/admissible mismatch `n=1`** under offset 0; exact one-place shift through `n=100` |
| A211480-C3 Barker recurrence | inside `%F` “Conjectures” block | no failure for the full legal tested range `n=5..100`; unproved beyond the bound |
| A211480-C4 Etienne compound formula | `%F` “Conjecture” | **refuted at smallest mismatch `n=1`**; both printed expressions are stale by one place throughout the tested window |
| corrected `(2*n+1)^2//3` | reader correction, not source conjecture | no mismatch for `n=0..100`; finite evidence only |

A source formula remains quoted exactly even when the corrected-offset test
refutes it.  No source statement is silently repaired in this inventory.

## 5. Other `%C` material: context, not invented conjectures

The remaining comment lines were retained as context but are **not** promoted
to conjectures or marked verified:

1. `%C For a guide to related sequences, see A211422.` is a cross-reference.
2. Wesley Ivan Hurt's comment says:

   > For n>2, this is the number of 1's in the partitions of 4n-4 into 4
   > parts. - _Wesley Ivan Hurt_, Mar 13 2014

   It is not labeled “Conjecture.”  The present executable does not test this
   four-part statistic; its status here is **nonconjectural context,
   unverified in this assignment**.  The strict domain `n>2` is recorded but
   not repurposed.
3. Luce Etienne's later comment says:

   > List of triples: [4*k*(3*k-1), 4*k*(3*k+1), 3*(2*k+1)^2], respectively
   > A014642, 8*A005449, 3*A016754. - _Luce ETIENNE_, May 31 2017

   This interleaving/list description is also not labeled “Conjecture.”  It is
   **nonconjectural context, unverified in this assignment**.  No new
   quantifiers or equality claim are inferred from the terse wording.

The `%p` Maple procedure and `%t` Mathematica programs are code snippets, not
additional conjectural fields.  The `%Y` cross-references and `%H` b-file link
likewise do not create further conjectures.

## 6. Reproducible evidence boundary

The executable artifact is
[`A211480Experiments.py`](A211480Experiments.py), with its retained run report
in [`A211480Experiments.md`](A211480Experiments.md).  It uses exact integers
and exact Sage rational functions expanded as exact-coefficient formal
series.  It enumerates the two sides of Beck's
claim from their actual object predicates, checks all printed source terms,
and audits the two stale formula families independently.

A finite check through 100 cannot prove Beck's universal equality, the Barker
recurrence for all legal indices, either corrected formula, or eventual
behavior.  The counterexamples at `n=1`, however, are complete exact
refutations of the corresponding literal corrected-offset universal formulas.
