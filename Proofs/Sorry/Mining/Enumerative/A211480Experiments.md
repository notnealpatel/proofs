# OEIS A211480 exact experiments

This report records the reproducible run of
[`A211480Experiments.py`](A211480Experiments.py).  It audits the actual
conjectural fields in canonical OEIS A211480 revision 44, preserves the
corrected offset `0,2`, and tests the literal stale formulas before considering
any shift.

## 1. Source and experiment boundary

The primary input is the complete canonical OEIS internal HTML at

```text
/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/
  fetch-1792909197239-5e8c4ad.html
```

with immutable SHA-256

```text
72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f
```

It identifies `%I #44 Jun 10 2023 08:09:08`.  This source is an **OEIS
canonical internal record, not a paper**.  The full input and complete
conjecture inventory are described in
[`A211480Inventory.md`](A211480Inventory.md).

The executed combinatorial range was every integer `0 <= n <= 100`.  The
Barker recurrence was checked on its entire legal subrange `5 <= n <= 100`.
All 47 canonical terms printed in `%S`, `%T`, and `%U`, namely `a(0)` through
`a(46)`, were checked.  Search order was increasing `n`, so the reported
`n=1` witnesses really are the smallest mismatches in the source domain.

All mathematical values were exact Python integers or Sage rationals.  No
floating-point value was used to count objects, extract coefficients, divide,
or compare formulas.  Decimal elapsed times are diagnostics only.

## 2. Sage and `sagedoc` availability

`sagedoc` was installed at `/home/exedev/bin/sagedoc`.  It was not allowed to
guess a Python from `PATH`; the required interpreter was supplied explicitly:

```console
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc PolynomialRing
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc PowerSeriesRing
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Partitions
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc version
```

Each whitespace-free query returned an exact, case-sensitive public
`sage.all` JSON hit.  Relevant documented facts were:

- `PolynomialRing(QQ, 'x')` constructs the exact univariate polynomial
  ring over the rational field.  The executable takes its fraction field and
  constructs the printed GF as an exact rational function before expansion.
- `PowerSeriesRing(base_ring, name=None, ..., default_prec=None, ...)`
  constructs a univariate formal power-series ring over the given base ring;
  its documentation gives `PowerSeriesRing(QQ, 'x')` as the exact rational
  example and documents `default_prec`.
- `Partitions(n, **kwargs)` is the combinatorial class of integer partitions
  of `n`, and `length=k` means **exactly** `k` parts.  This confirmed the Sage
  convention, although the principal partition check deliberately uses a
  transparent custom nondecreasing positive-triple enumerator.
- `version()` reports the Sage version.  The executable uses
  `sage.version.version` directly to avoid the documented deprecation of the
  public wrapper.

A focused interpreter probe printed:

```text
/opt/sage-10.9/bin/python
SageMath version 10.9, Release Date: 2026-05-04
Power Series Ring in x over Rational Field
Partitions(6, length=3) = [[4,1,1], [3,2,1], [2,2,2]]
```

The final line uses Sage's decreasing convention.  Reversing each gives the
custom enumerator's nondecreasing hand list without changing the unordered
objects.

## 3. Actual objects and independent enumerators

### Signed triples

The source defines `a(n)` as the number of ordered signed triples
`(w,x,y) in [-n,n]^3` satisfying `w+2*x+3*y=1`.  The script ranges independently
over `x,y`, sets the unique candidate `w=1-2*x-3*y`, and checks `-n<=w<=n`.
This is exhaustive but avoids wasting a third loop.  The triple remains
ordered and no permutation quotient is taken.

### Three-part partitions

For the Beck target, the script generates `p,q` and sets
`r=4*n+2-p-q`, retaining exactly `1<=p<=q<=r`.  Therefore it counts each
unordered partition into exactly three positive parts once.  It does not count
compositions, permit zero parts, or confuse “three parts” with “parts at most
three.”  This code shares neither a recurrence nor a generating-function
implementation with the signed-triple enumerator.

### Hand boundary cases

The executable printed the complete object sets at the first two indices:

```text
n=0 signed_solutions=[]
n=0 positive_nondecreasing_partitions_of_2=[]
n=1 signed_solutions=[(0, -1, 1), (1, 0, 0), (-1, 1, 0)]
n=1 positive_nondecreasing_partitions_of_6=[(1, 1, 4), (1, 2, 3), (2, 2, 2)]
```

Thus `a(0)=0` is not being manufactured by an empty-partition convention, and
the three ordered signed solutions at `n=1` can be inspected directly.
Likewise, the partition side has no object at total 2 and exactly the three
shown objects at total 6.

## 4. Direct finite results

The independent counts agreed throughout `0..100`:

```text
first_12_signed_counts=[0, 3, 8, 16, 27, 40, 56, 75, 96, 120, 147, 176]
beck_partition_mismatches=none
corrected_floor_mismatches=none
```

Here `corrected_floor_mismatches` compares direct signed-triple counts with the
reader-shifted candidate

\[
\left\lfloor(2n+1)^2/3\right\rfloor.
\]

It is not a claim that the source printed this corrected formula, and agreement
through 100 does not prove it for every `n`.

The exact direct count agreed with every literal source term:

```text
source_terms_a0_through_a46=[0, 3, 8, 16, 27, 40, 56, 75, 96, 120,
147, 176, 208, 243, 280, 320, 363, 408, 456, 507, 560, 616, 675,
736, 800, 867, 936, 1008, 1083, 1160, 1240, 1323, 1408, 1496,
1587, 1680, 1776, 1875, 1976, 2080, 2187, 2296, 2408, 2523,
2640, 2760, 2883]
source_term_mismatches=none
```

## 5. Barker's two conjectures

### Literal generating function: refuted under corrected offset

The literal quotient was first constructed as an exact Sage rational function
over `Frac(QQ[x])`, then coerced to an exact-coefficient formal series at the
explicit precision 103:

\[
G(x)=\frac{x^2(3+2x+3x^2)}{(1-x)^3(1+x+x^2)}.
\]

Its coefficients begin

```text
printed_gf_exact_parent=Fraction Field of Univariate Polynomial Ring in x over Rational Field
printed_gf_coefficients_x0_through_x11=
[0, 0, 3, 8, 16, 27, 40, 56, 75, 96, 120, 147]
```

All extracted values were checked to have denominator 1 before conversion to
integers.  With corrected offset zero, direct coefficient comparison gives

```text
printed_gf_vs_corrected_offset_first_mismatch=(1, 0, 3)
```

meaning `[x^1]G=0` but `a(1)=3`.  This exact hand-sized witness refutes the
literal corrected-offset generating-function assertion.

The shift diagnosis was then tested separately:

```text
printed_gf_shift_check_coeff_x_n_plus_1_vs_a_n=none
reader_shifted_x_not_x_squared_gf_mismatches=none
```

Thus `[x^(n+1)]G=a(n)` for `0<=n<=100`, and replacing the leading `x^2` by
`x` gives the checked corrected coefficients.  This is a bounded diagnosis and
reader repair, not a modification of the quoted OEIS field.

### Literal recurrence: no bounded failure

The source recurrence was evaluated directly on signed-triple counts:

\[
a(n)=2a(n-1)-a(n-2)+a(n-3)-2a(n-4)+a(n-5),\qquad n\geq5.
\]

The output was

```text
recurrence_legal_test_range=5..100
recurrence_failures=none
```

The start at 5 is legal and inclusive: its last term is `a(0)`.  Algebraically,
the source GF denominator expands exactly as

\[
(1-x)^3(1+x+x^2)=1-2x+x^2-x^3+2x^4-x^5,
\]

which gives this homogeneous recurrence from coefficient 5 onward.  A
one-place shift preserves that recurrence, so the GF counterexample does not
imply a recurrence counterexample.  The executed recurrence agreement remains
finite evidence, not a proof for all `n>=5`.

## 6. Etienne's compound formula

The first printed expression was implemented independently and unchanged:

\[
E_1(n)=\frac{
  8\lfloor n/3\rfloor(2n-3\lfloor n/3\rfloor-1)
  +3\left(1-(-1)^{n+2-\lfloor(n+2)/3\rfloor}\right)}{2}.
\]

Its numerator was checked for exact divisibility by 2 at every evaluated
index.  It was **not assumed** to equal the second expression

\[
E_2(n)=\left\lfloor(2n-1)^2/3\right\rfloor.
\]

The independent output was:

```text
etienne_first_values_n0_through_n11=[0, 0, 3, 8, 16, 27, 40, 56, 75, 96, 120, 147]
etienne_second_values_n0_through_n11=[0, 0, 3, 8, 16, 27, 40, 56, 75, 96, 120, 147]
etienne_first_vs_corrected_a_first_mismatch=(1, 0, 3)
etienne_second_vs_corrected_a_first_mismatch=(1, 0, 3)
etienne_two_printed_expressions_mismatches=none
etienne_first_shift_check_E1_n_vs_a_n_minus_1=none
etienne_second_shift_check_E2_n_vs_a_n_minus_1=none
```

Consequently the full compound assertion is false under the corrected offset
at its smallest mismatch `n=1`: both right-hand expressions are 0, while the
three displayed signed solutions show `a(1)=3`.  Both expressions agree with
each other on `0..100` and each agrees with `a(n-1)` on `1..100`; the first
parity/floor expression is therefore empirically stale too.  The latter
observation was discovered by evaluation, not assumed from the simpler floor
formula.

## 7. Material deliberately not tested as a conjecture

The program prints these diagnostics:

```text
hurt_comment_tested=no (context, not marked conjectural)
etienne_list_of_triples_comment_tested=no (context, not marked conjectural)
```

Hurt's four-part-partition comment for `n>2` and Etienne's later three-list
interleaving comment are `%C` context not labeled as conjectures.  They remain
unverified here and were not converted into invented conjectural statements.

## 8. Command, retained output, and timing

The script's SHA-256 for the retained run was

```text
9b302716065514155f2d04db8f5a8ada9f1d28ec4b69f22628c79a544bc776e4
```

It was run in the background from the repository root as required:

```console
/usr/bin/time \
  -f '\nexternal_elapsed_seconds=%e\nmax_rss_kib=%M\nexit_status=%x' \
  /opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Enumerative/A211480Experiments.py \
  > /tmp/A211480Experiments.out \
  2> /tmp/A211480Experiments.err
```

Environment and timing recorded by that run:

```text
sys.executable=/opt/sage-10.9/bin/python
python=3.14.7 | packaged by conda-forge | (main, Sep  2 2026, 21:08:32) [GCC 15.3.0]
sage=10.9
platform=Linux-6.12.113-x86_64-with-glibc2.39
n_range=0..100
oeis_offset=0,2
enumeration_elapsed_seconds=0.178406
gf_elapsed_seconds=0.011153
total_elapsed_seconds=0.189773
external_elapsed_seconds=2.44
max_rss_kib=221828
exit_status=0
status=PASS_WITH_LITERAL_SOURCE_COUNTEREXAMPLES
```

`PASS_WITH_LITERAL_SOURCE_COUNTEREXAMPLES` means the executable behaved as
expected: all internal cross-checks passed, while it successfully exposed the
known literal-source failures rather than treating them as a process failure.
An unexpected source-term, enumeration, shift, GF, recurrence, or formula
result makes the program exit nonzero.

## 9. Exact conclusions and limitations

| statement | result of this run |
|---|---|
| Beck signed triples = three-part partitions | exact agreement for `n=0..100` only |
| corrected reader floor `(2*n+1)^2//3` | exact agreement for `n=0..100` only |
| all canonical listed terms | all 47 agree with direct enumeration |
| Barker literal GF at corrected offset | false; smallest mismatch `n=1` |
| Barker recurrence | exact agreement for `n=5..100` only |
| Etienne first literal expression | false; smallest mismatch `n=1` |
| Etienne final literal floor | false; smallest mismatch `n=1` |
| the two Etienne expressions | agree for `n=0..100`; no universal proof |

The `n=1` object lists validate each counterexample without relying on a long
computation.  Conversely, the absence of a mismatch through 100 cannot prove a
universal partition interpretation, formula, or recurrence.  No statement is
made about indices above the executed bound, except that one exact
counterexample suffices to refute each affected universal literal formula.
