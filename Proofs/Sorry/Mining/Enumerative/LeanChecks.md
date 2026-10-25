# PartitionClaims: source-to-definition audit and Lean checks

## Source and scope

- **Primary source:** Arindam Roy, *Log-concavity And The Multiplicative Properties of Restricted Partition Functions*, arXiv:2404.03153v4, 10 May 2025.
- Local source: `/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2404-03153/paper.tex`.
- SHA256, independently checked: `350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e`.
- Read definitions and **all active statements** in source lines 440–624, plus the definitions of partitions, log-concavity, abundance, and Conditions 1/2 earlier in the source. Source lines 440–441 close a disabled `\iffalse` block; lines 587–594 and 601, 603–609 are comments, not additional active conjectures.
- This module handles the power-partition family and preserves the literal m-ary classification. It does not claim to formalize every theorem in these lines. Full-paper inventory is assigned separately.
- The m-ary family is **already present**, not newly discovered: `Proofs/Enumerative/BirchErdosQaryPartition.lean`, `IsQPow` (line 234), `qary` (line 255). There `qary` is the cardinality of the same filter of `Nat.Partition n`. This module introduces no m-ary recurrence and makes no novelty claim for that family. No import/equivalence theorem to that local module is claimed; its `.olean` was unavailable. The bridge to mathlib `restricted` is proved here.

## API discovery and representation

`leandoc` was available at `/home/exedev/go/bin/leandoc`. Exact queries `Nat.Partition`, `Nat.Partition.restricted`, `Fintype.card_subtype`, `Fintype.card_eq_one_iff`, `Fintype.one_lt_card_iff`, `Multiset.eq_replicate_card`, and the natural power-order lemmas were used before the corresponding proof work. Results were parsed as objects with `mode`, `matches`, and optional `candidates`. A broad concept query `partition zero card positive parts` was excessively broad; its spilled response was read once, not rerun. Subsequent searches were focused. Generated metadata for `Nat.Partition.partition_zero_parts` and `partition_one_parts` lacked signatures, so the exact source declarations were inspected and actual Lean compilation settled their use.

Focused source inspection: `.lake/packages/mathlib/Mathlib/Combinatorics/Enumerative/Partition/Basic.lean`, lines 57–210. `Nat.Partition n` has a multiset `parts`, positivity of every member, and sum `n`. It is finitely enumerable; its zero and one types are unique. `restricted n P` is `Finset.univ.filter (fun p => ∀ a ∈ p.parts, P a)`.

The selected statements concern cardinalities of partitions, not permutations, pattern occurrences, polynomial coefficients, or formal power series. No APIs for those unrelated objects are needed. The fractional-series statement below is blocked rather than modeled by an unrelated arbitrary sequence.

### Semantic mapping

| Source component | Lean meaning |
|---|---|
| partition of the integer `n` | `Nat.Partition n`, not a partition into `n` parts |
| weak, unordered partition with unrestricted multiplicities | multiset of positive parts; reordering identified; equal occurrences are not coloured |
| `p^k(n)`, line 446 | `powerPartitionCount k n = Fintype.card (PowerPartitions k n)` |
| allowed kth-power part | `∃ j : ℕ, 0 < j ∧ a = j ^ k`; `k` fixed, `j` not an extra colour |
| `b^m(n)`, line 543 | `maryPartitionCount m n = Fintype.card (MaryPartitions m n)` |
| allowed m-ary part | `∃ e : ℕ, a = m ^ e`, including exponent zero and hence part one |
| empty-size convention | exactly one empty partition; both counts at zero proved to be one |
| intended `k`, `m` domains | cutoff table only `k=2,...,6`; m-ary claim only `2≤m≤5`; generic support definitions harmlessly extend outside them |
| weak log-concavity at `n` | `0 < n ∧ a (n-1) * a (n+1) ≤ a n ^ 2` |
| source `n > N`, lines 486–487 | `LogConcaveAfter a N := ∀ n, N < n → WeakLogConcaveAt a n` |
| **smallest** cutoff | `LogConcaveAfter a N ∧ ∀ M, LogConcaveAfter a M → N ≤ M` |
| table header | `OrderedPositivePair a b := 0 < a ∧ a ≤ b`; this implies both sizes positive |
| equality | actual product equals actual sum-index count |
| failure of `product ≥ count` | actual product **strictly less** than actual sum-index count |

The positivity guard rules out any claim about neighbor comparisons at zero, where natural subtraction would truncate. All inequalities use natural products and powers; there is no truncated subtraction of counts. Positivity and nonemptiness of both finite classes are proved for every size using the all-ones multiset. Count-to-`restricted` bridges are also proved, with no recurrence equivalence obligation hidden.

## Formalized source claims

### Square Table 2, source lines 466–484, label `p^k(n)_conj`

`Table2EqualityRows` and `Table2FailureRows` contain **every row verbatim**. In particular, the failure exclusion lists for `m=2` and `m=3` retain the entries below the header range instead of silently changing them. `Table2Equality` and `Table2Failure` additionally impose the header. The predicates use list membership purely for finite numerical lists, not for partition enumeration.

`squareTableClaim` quantifies over every positive ordered pair and asserts both biconditionals: equality iff equality table, and strict failure iff failure table. Thus the classification, not merely one implication or a bounded test, is encoded. In the complement, arithmetic trichotomy forces strict success. `square_table_conjecture : squareTableClaim` is an explicit **admission using `sorry`**, not a verified classification. Parent-reported bounded experiments found no mismatches for `1≤m≤n≤250`; this is not a universal proof and is not independently reproduced in this file.

### Minimal cutoff Table 3, source lines 486–499

`PowerCutoffTable` has exactly five rows:

| k | least N for every n > N |
|---|---:|
| 2 | 1041 |
| 3 | 15655 |
| 4 | 637854 |
| 5 | 2507860 |
| 6 | 35577568 |

`powerPartition_minimalCutoffs` quantifies over `k N`, assumes membership in this **fixed numerical graph**, and concludes actual-count eventual weak log-concavity **and leastness**. It does not allow an arbitrary sequence in place of `p^k`, and it is not merely an upper bound. This is the second and only other **admitted theorem**.

**k=1 discrepancy:** the prose says `k≤6` while the displayed table and caption specify `k=2,...,6`. The ordinary-partition case is not a new unresolved conjecture: the paper earlier recalls log-concavity for `n>25`. The intended ordinary cutoff is 25, but no `k=1` table row is printed. The module proves that exponent one counts all ordinary partitions; it does not claim to prove their least cutoff or silently include an invented row in Table 3. This is an explicit unencoded prose case, not a mathematical assertion of unknownness.

### Literal m-ary Table 4, source lines 558–602, label `m-ary partition`

`Table4EqualityRows` and `Table4FailureRows` include **all four bases and all finite/congruence/interval rows**. Raw rows are separated from header-restricted predicates so source inconsistencies remain observable:

- Base 3 equality has **α=8, β=7,8**, not the repaired/symmetrized α=7, β=8.
- Base 3 failure has **α=5, β=4,5,7,8**. The β=4 entry is below the header.
- Base 5 last equality rectangle is **7≤α≤9 and 6≤β≤9**. Parts of it violate β≥α; these are retained raw and excluded by the printed header, not moved to other pairs.
- Binary α=1 failure cell is **blank**, and remains blank. No missing residue class is inserted.

`maryTableClaim` states the full equality/failure iff classification for every positive ordered pair at every base `2≤m≤5`. It is a genuine proposition about the actual counts, **not an asserted axiom/theorem**. The theorem `not_maryTableClaim` proves it false in ordinary Lean: at base 2 and α=β=1, the count at one is one, and there are at least two distinct partitions at two (`2`, `1+1`), so the product is strictly smaller. The failure table has no such row. This proof needs only a lower bound at two, not a guessed recurrence or executable evaluation. It is independent of both admissions, as the axiom audit confirms.

## Other statements read, not silently replaced or weakened

- Line 442: asymptotic form and decreasing nth-root assertion are not encoded. Turning an asymptotic equivalent alone into eventual monotonicity needs further regularity; no such bridge is invented.
- Lines 460–464: prior eventual log-concavity and the eventual multiplicative theorem for the power family are not separately formalized. The printed ordering of `∃N_k` and `for all k` needs its family-dependent reading (`∀k ∃N_k`); this module focuses on the specified concrete conjectures, not a replacement theorem.
- Lines 502–508: fractional partition function is not encoded. The source writes `(q;q)_∞^α` with positive exponent, yet invokes positive-parameter partition results usually using a reciprocal power. Already α=1 has a negative q coefficient under the printed convention. Coefficient ring, formal/analytic exponentiation, sign convention, and the cited `N_α` must be settled before formalization. No arbitrary sequence parameter stands in for this function.
- Lines 512–518: the multiset-partition theorem is not encoded. Its external Gajdzica Theorem 1.1 hypotheses are not stated here, and repetitions among the `a_i` require settling coloured-kind versus uncoloured-value counting. A filter on allowed values would discard potentially meaningful multiset multiplicities.
- Lines 523–534: the log-polynomial theorem and its `o(...)` data are not encoded. The theorem uses `s` without introducing a relationship to its general sequence; the displayed special-family formula also needs independent checking (the sign of the `r/n` term is suspicious). No arbitrary definition is used to make it tautological.
- Line 557: neither-log-concave/nor-log-convex assertion for m-ary counts and proposed base≥6 pattern are not proved here. Commented-out prospective table rows are not active conjectures and are not promoted to claims.

## Questions 1 and 2: exact text and blockers

Source lines 617–619:

> Does there exist a sequence that is neither log-concave nor log-convex, yet satisfies Condition 1 and is deficient?

Source lines 622–624:

> Does there exist a sequence that is neither log-concave nor log-convex, yet satisfies Condition 2 and is abundant?

Both concern genuinely existential **general positive-real sequences**, not these fixed partition families. Neither is formalized in this module. Precise blockers:

1. Conditions 1/2 originally involve `N+k`, where `N` is supplied as an eventual log-concavity/convexity threshold. For a sequence explicitly neither, that threshold is not supplied. The question does not state whether to fix a baseline N, existentially choose it, or require the condition uniformly over N. Choosing one silently changes the question.
2. The introduction uses eventual log-concavity/convexity and abundance/deficiency with finite exceptions; later examples discuss specific starting indices. The questions do not fix global versus eventual domains, or the meaning of “neither” relative to those choices. A formal answer must settle them, not use a convenient global reading.
3. No arbitrary `ℕ→ℕ` sequence or partition count is substituted for an existential `ℕ→ℝ` positive sequence. Parent agreed to retain these as blocked source questions pending clarification.

## Checks and diagnostics

Environment: `leanprover/lean4:v4.33.0-rc1`; `lake env lean --version` reported Lean 4.33.0-rc1, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`, x86_64 Linux, Release. Imports are prebuilt `Mathlib`; no shared build files were changed. Every compilation was run through `tool_task` with a 600-second timeout.

Command (exact final artifact):

```sh
lake env lean -DautoImplicit=false Proofs/Sorry/Mining/Enumerative/PartitionClaims.lean
```

Compiler progression retained in `/tmp/partition-*-check.log`:

1. `partition-initial-check.log`, exit 1: module doc before import was rejected. Converted to ordinary block comment.
2. `partition-core-check.log`, exit 1: typed RHS missing for tactic expression in theorem signature, positivity binder not introduced, and subtype aliases not reducible for subsingleton inference. These errors caused temporary synthetic `sorryAx` dependencies; this output is **not successful proof evidence**.
3. `partition-core-repair-check.log`, exit 0: all original support verified; only the two intended conjecture admissions use `sorryAx`.
4. `partition-support-check.log`, exit 0: includes the binary refutation and all-high-k source example proof. Only warnings are the two intended `declaration uses sorry` warnings.
5. `partition-final-check.log`, **exit 0**: exact final Lean artifact rechecked. Includes `#print` for both actual counts, neighbor inequality, least-cutoff predicate, full table claims, and `#check @...` for the two admissions and refutation. Only warnings are at lines 209 and 256 for the two intended admissions. Printed signatures:

```text
powerPartition_minimalCutoffs : ∀ (k N : ℕ), PowerCutoffTable k N →
  IsLeastLogConcavityCutoff (powerPartitionCount k) N
square_table_conjecture : squareTableClaim
not_maryTableClaim : ¬maryTableClaim
```

Axiom audit is embedded in the Lean file for all claimed proofs. All proved support/cardinality bridges and `not_maryTableClaim` have dependencies contained in ordinary `[propext, Classical.choice, Quot.sound]`; the nonemptiness witnesses use only `[propext]`, and the all-ones uniqueness uses `[propext, Quot.sound]`. **None of those proved lemmas contains `sorryAx`.** Exactly `powerPartition_minimalCutoffs` and `square_table_conjecture` do contain `sorryAx`; they are conjecture statements, not completed proofs. No new axioms, `native_decide`, native execution trust, `#guard` proof substitutes, or admissions hidden in definitions are used.

## Bounded, independent source-example enumeration

The following Python script was run via `tool_task` (60-second timeout), exit 0. It enumerates actual nondecreasing tuples summing to n, with duplicates of parts permitted, rather than relying on an unproved recurrence. This is executable finite evidence, not a Lean proof. The generic statement `p^k(4)=1` for **every** k≥3 is additionally proved in Lean as `powerPartitionCount_at_four_of_three_le`.

```python
from functools import lru_cache
@lru_cache(None)
def partitions(n, minimum=1):
    if n == 0:
        return ((),)
    return tuple((a,) + tail for a in range(minimum, n+1)
                 for tail in partitions(n-a, a))
def power_parts(k,n):
    allowed={j**k for j in range(1,n+1)}
    return [p for p in partitions(n) if all(a in allowed for a in p)]
def mary_parts(m,n):
    allowed={1}
    p=m
    while p<=n:
        allowed.add(p)
        p*=m
    return [p for p in partitions(n) if all(a in allowed for a in p)]
for k,expected in [(1,5),(2,2),(3,1),(4,1),(5,1),(6,1)]:
    ps=power_parts(k,4)
    assert len(ps)==expected, (k,ps)
    print(f'p^{k}(4)={len(ps)}: {ps}')
for m,expected in [(2,4),(3,2),(4,2),(5,1),(6,1)]:
    ps=mary_parts(m,4)
    assert len(ps)==expected, (m,ps)
    print(f'b^{m}(4)={len(ps)}: {ps}')
for n in [1,2]:
    ps=mary_parts(2,n)
    print(f'b^2({n})={len(ps)}: {ps}')
assert len(mary_parts(2,1))**2 < len(mary_parts(2,2))
```

Observed output:

```text
p^1(4)=5: [(1, 1, 1, 1), (1, 1, 2), (1, 3), (2, 2), (4,)]
p^2(4)=2: [(1, 1, 1, 1), (4,)]
p^3(4)=1: [(1, 1, 1, 1)]
p^4(4)=1: [(1, 1, 1, 1)]
p^5(4)=1: [(1, 1, 1, 1)]
p^6(4)=1: [(1, 1, 1, 1)]
b^2(4)=4: [(1, 1, 1, 1), (1, 1, 2), (2, 2), (4,)]
b^3(4)=2: [(1, 1, 1, 1), (1, 3)]
b^4(4)=2: [(1, 1, 1, 1), (4,)]
b^5(4)=1: [(1, 1, 1, 1)]
b^6(4)=1: [(1, 1, 1, 1)]
b^2(1)=1: [(1,)]
b^2(2)=2: [(1, 1), (2,)]
```

These agree with all printed n=4 examples within the tested finite parameter bounds. The Python script does not certify infinite cutoff claims. No computation here tests beyond n=4. Larger table/cutoff experiments are assigned separately; reported results are not mistaken for proof.

## Integration recheck

The finalized Lean file was copied unchanged into the active batch workspace and rechecked with the exact command above, through a bounded background task. It passed, exit 0, with the same two admission warnings at lines 209 and 256 and no errors. Raw integration output is `/tmp/enumerative-round1-integrated-lean.log`. The embedded axiom audit again showed `sorryAx` only for the two named conjecture admissions; `not_maryTableClaim` and all audited support/bridge proofs remained admission-free. A separate read-only reviewer independently inspected the original source, APIs and theorem types and reran the compiler successfully, finding no actionable fidelity or dependency defect. See `Review.md` for the durable integration/review record. This appended integration note does not change the reviewed Lean code.

