# Round 4 OEIS conjecture-seed attempt

## Result

**One seed is selected: OEIS A211480.**  This is a repository-scoped discovery, not a claim that the conjecture is new to the literature or still unresolved outside the current canonical OEIS record.  The canonical record contains an actual, precise comment explicitly labeled “Conjecture”; the identifier and the corresponding counting equality were not found in the inspected repository scope.  No paper is selected and the manifest is unchanged.

The selected canonical comment is:

> Conjecture: Number of partitions of 4n+2 into 3 parts. - George Beck, Mar 23 2023

It occurs in the internal record at `https://oeis.org/A211480/internal`, revision **#44, Jun 10 2023 08:09:08**, in the `%C` field immediately after the definition and two preceding comments.  The same record defines

> Number of ordered triples (w,x,y) with all terms in {-n,...,0,...,n} and w + 2x + 3y = 1.

in `%N`, gives initial terms

`0, 3, 8, 16, 27, 40, 56, 75, 96, 120, ...`,

and has offset `%O 0,2`.  Thus the conjecture is read at the corrected offset as an equality for every natural `n`, including `n = 0`; “partitions ... into 3 parts” means unordered integer partitions into exactly three positive parts, not compositions, labeled triples, or partitions with at most three parts.

Canonical retrieval was saved at

`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792909197239-5e8c4ad.html`

with SHA256

`72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f`.

## Precise proposed formalization and proof frontier

A faithful theorem target is

\[
\forall n\in\mathbb N,\quad
\#\{(w,x,y)\in\mathbb Z^3:
-n\le w,x,y\le n\ \land\ w+2x+3y=1\}
=
\#\{\lambda\vdash 4n+2: \ell(\lambda)=3\}.
\]

In Lean, the right side should be a filtered finite type or `Finset.univ.filter` over `Nat.Partition (4*n+2)` with `Multiset.card p.parts = 3`.  The left side should use a finite integer box (for example three copies of `Finset.Icc (-(n : ℤ)) n`) and filter by the displayed linear equation.  This avoids replacing either object by a numerical lookalike.

A useful proof frontier is to establish bijectively, or derive independently, that both sides equal

\[
\left\lfloor\frac{(2n+1)^2}{3}\right\rfloor.
\]

That closed form is a reader-suggested route, not the selected OEIS conjectural comment.  In particular, the current record also prints a conjectural formula `floor((2*n-1)^2/3)`, which is incompatible with the record's corrected offset and fails already at `n=1`; it must **not** be silently imported into the formal statement.  The shifted expression above matched the bounded exact check but is not thereby proved universally.

## Exact finite check

An independent Python enumeration used signed ordered triples on the left and nondecreasing positive triples `a <= b <= c`, `a+b+c=4*n+2`, on the right.  The exact executable check was:

```python
# Exact bounded independent enumerations for the A211480 conjectural comment.
def triples(n):
    return sum(w + 2*x + 3*y == 1
               for w in range(-n,n+1)
               for x in range(-n,n+1)
               for y in range(-n,n+1))

def p3(N):
    return sum(a+b+c == N
               for a in range(1,N+1)
               for b in range(a,N+1)
               for c in range(b,N+1))

for n in range(101):
    assert triples(n) == p3(4*n+2)
assert [triples(n) for n in range(10)] == \
       [0,3,8,16,27,40,56,75,96,120]
assert (2*1-1)**2//3 == 0 != triples(1)
for n in range(101):
    assert triples(n) == (2*n+1)**2//3
print("PASS")
```

It passed for every `0 <= n <= 100`, matched the first ten canonical terms, exposed the stale printed formula at `n=1`, and matched the shifted closed form throughout the same window.  This is finite evidence only, not a proof of the conjecture or of the closed form.

## Identifier and semantic deduplication

The initial narrow command searched exactly the requested directories and local manifest:

```text
rg -n -i 'A182372|A211480|A239657|partitions of 4.?n.?\+.?2 into 3|ordered triples.*w.*2.?x.*3.?y|two sorts of parts|2-dense sublists' \
  Proofs/Enumerative Proofs/Sorry/Enumerative \
  Proofs/Sorry/Mining/Enumerative/manifest.json
```

It exited 1 with no matches.  Because identifier absence alone is insufficient, a widened, still file-type-scoped search covered `Proofs` and `Palomar` for `A211480`, partitions into exactly three parts, the `4n+2` parameterization, and the signed-triple equation.  It found no A211480 declaration and no equivalent equality.  The substantive nearby infrastructure is `Proofs/Enumerative/PartitionConjugation.lean`, which has generic filtered counts for partitions with exactly `k` parts and their conjugates; it does not state or prove this signed-box-triple equality.  Incidental occurrences of the numeral expression `4*n+2` in unrelated analysis, number-complexity, and binomial files are not semantic duplicates.

Accordingly, within the inspected repository scope, A211480 is unused both as an identifier and as a mathematical assertion.  This bounded search does not establish corpus-wide or literature-wide novelty.

## Other retrieved candidates (not selected)

No further OEIS search was performed after the three already retrieved candidates.

- **A182372**, internal revision **#81, Nov 05 2025 15:35:33**, was retrieved at `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792909196259-9d9508b.html`, SHA256 `7267d3e26c10e39c295674092c3ad67f67b9aa186a32e92394f2dfb301cb3442`.  Its Joerg Arndt comment conjectures an interpretation by partitions into two alternating sorts.  It was not selected because its “successive parts” and treatment of equal-size runs require more semantic reconstruction than A211480's direct two-cardinality equality.

- **A239657**, internal revision **#69, Nov 26 2025 21:52:02**, was retrieved at `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792909198247-2bb0c1b.html`, SHA256 `5983841d30a5cd9a7f19ff7059918bbcfc54bff8bff20a007e1bebd262c87f80`.  Its Omar E. Pol comment conjectures a difference between a consecutive-part partition count and a count of 2-dense divisor sublists.  It was not selected because A211480 has a cleaner object domain and a more immediate exact formalization frontier.

These are retained as checked alternatives, not additional seeds.  The prohibited Round-3 IDs A000009, A000726, A001935, and A035959 were neither reselected nor retrieved in this attempt.
