# A211480 support bridge checks

## Scope and dependency contract

`A211480Support.lean` proves only the bridge from actual three-part
`Nat.Partition` objects to the finite coin-triple class.  It imports:

- `Sorry.Mining.Enumerative.A211480Claims` for `threePartPartitions` and
  `threePartCount`;
- `Sorry.Mining.Enumerative.A211480Lattice` for the independently owned exact
  definitions `coinTriples` and `coinCount`;
- `Enumerative.PartitionConjugation` for
  `PartitionConjugation.card_card_parts_eq_eq_card_sup_parts_eq`.

For isolated checking before the independently written lattice module was
integrated, the support module was compiled against a temporary dependency
with the settled exact contract:

```lean
def coinTriples (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (k + 1)).product
    ((Finset.range (k + 1)).product (Finset.range (k + 1)))).filter fun p =>
      p.1 + 2 * p.2.1 + 3 * p.2.2 = k

def coinCount (k : ℕ) : ℕ := (coinTriples k).card
```

That temporary module is not part of this handoff; the parent will supply the
independently reviewed implementation with this same contract.

## Definition and theorem audit

The proof maps a partition with largest part exactly three to

```text
(count 1, count 2, count 3 - 1).
```

The load-bearing facts proved in the module are:

1. Positive parts with supremum three consist only of `1`, `2`, and `3`, so
   their multiset is exactly the sum of the corresponding replicated
   multisets.
2. Supremum three forces `count 3 > 0`, making subtraction by one faithful.
3. If a partition has total `k + 3`, its count triple satisfies
   `r + 2*s + 3*t = k`.
4. The inverse sends `(r,s,t)` to the partition with parts
   `r` copies of `1`, `s` copies of `2`, and `t+1` copies of `3`.
5. The two maps are injective/surjective on the filtered finite classes.

This yields the generic admission-free result

```lean
theorem card_sup_three_eq_coinCount (k : ℕ) :
  (Finset.univ.filter fun p : Nat.Partition (k + 3) =>
    p.parts.sup = 3).card = coinCount k
```

Conjugation then changes exactly-three-parts partitions of `4*n+2` into
partitions of the same integer with supremum three.  The hypothesis `1 ≤ n`
is used for the natural-number identity
`4*n+2 = (4*n-1)+3`, yielding:

```lean
theorem threePartCount_eq_coinCount (n : ℕ) (hn : 1 ≤ n) :
  threePartCount n = coinCount (4 * n - 1)
```

No theorem in `A211480Support.lean` uses `sorry`, `native_decide`, or the
admitted `partition_conjecture` from `A211480Claims`.

## Normal build

Command:

```text
lake build Sorry.Mining.Enumerative.A211480Support
```

Observed result:

```text
⚠ [8694/8697] Replayed Sorry.Mining.Enumerative.A211480Claims
warning: Proofs/Sorry/Mining/Enumerative/A211480Claims.lean:40:8: declaration uses `sorry`
✔ [8697/8697] Built Sorry.Mining.Enumerative.A211480Support (4.0s)
Build completed successfully (8697 jobs).
```

Exact build log: `/tmp/A211480Support-build.log`.

The warning is the pre-existing source conjecture in `A211480Claims`; the
axiom audit below confirms it is not a transitive dependency of any support
theorem.

## `autoImplicit=false` and axiom audit

Command:

```text
lake env lean -DautoImplicit=false /tmp/A211480SupportAudit.lean
```

The audit ran `#print axioms` on every lemma/theorem declared in the support
module. Exact log: `/tmp/A211480Support-axioms.log`.

Observed dependencies:

```text
parts_eq_replicate_counts: [propext, Classical.choice, Quot.sound]
count_three_pos:            [propext, Quot.sound]
count_equation:             [propext, Classical.choice, Quot.sound]
counts_mem_coinTriples:     [propext, Classical.choice, Quot.sound]
counts_injective:           [propext, Classical.choice, Quot.sound]
counts_surjective:          [propext, Classical.choice, Quot.sound]
card_sup_three_eq_coinCount:[propext, Classical.choice, Quot.sound]
threePartCount_eq_coinCount:[propext, Classical.choice, Quot.sound]
```

Thus the support bridge has only ordinary Lean/Mathlib foundational axioms;
there is no `sorryAx` and no native-code evaluation axiom in its dependency
closure.

## Parent integration closure (supersedes the temporary dependency caveat)

The parent integrated the independently written actual `A211480Lattice.lean`
(SHA-256 `8c92d7dd15035c520144cd2eb5e6ef9ff504fd540cf0a126b66feae3280c82b4`)
and rebuilt `A211480Support` and `A211480Signed` against it. The initial
five-module build and the final six-target aggregate build both succeeded.
The retained `Round5Build.log` ends `Build completed successfully (8700 jobs)`.
`Round5AxiomAudit.log` audits all eight support lemmas/theorems transitively
against the real integrated module: no support result depends on `sorryAx`.
The old isolated logs above are retained as development history, not substituted
for this integration evidence. See `Round5Review.md` for the separate clean
source-to-code review, exact commands, signed support, and remaining main
admission.
