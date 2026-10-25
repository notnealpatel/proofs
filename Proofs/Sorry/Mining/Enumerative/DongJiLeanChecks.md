# Dong–Ji Lean checks and source audit

## Scope and primary source

Only `DongJiClaims.lean` and this file are new; no old claims, imports root, or
configuration files were edited. The Lean module imports `Mathlib`, not a local
claims module whose `.olean` may be absent. Namespace:
`Mining.Enumerative.DongJiClaims`.

Primary source: Janet J. W. Dong and Kathy Q. Ji, *Higher Order Turán
Inequalities for the Distinct Partition Function*, **arXiv:2303.05243v1,
9 March 2023**. The retained arXiv abstract page
`/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792905487998-9326de2.html`
identifies v1 in its version link and submission history. Exact inspected TeX:

```
/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2303-05243/paper.tex
SHA256 d235195335f1ba8d7677d8a2e5415c354f1cbf70eb6768433ba9d085d7b31a64
```

The assignment covers the **three clauses of the final conjecture only**.
Historical log-concavity/higher-order Turán cutoffs, regular partitions `p_k`,
the separate ordinary partition function `p`, and spt are not asserted here.
There is no second paper or additional conjecture hidden in a combined theorem.

## Source-to-definition map

| Source location in `paper.tex` | Content | Lean encoding |
|---|---|---|
| 131 | `q(n)` counts partitions **of n into distinct parts** | `DistinctPartitions n := {p : Nat.Partition n // p.parts.Nodup}`; `q n := Fintype.card (DistinctPartitions n)` |
| 133 | Example claims eight distinct-part partitions of 9 | Independent exact subset check below confirms the count but detects two malformed printed entries |
| 134, 136–139 | Euler odd-part interpretation and generating product, with constant coefficient 1 | Not used as a replacement definition or assumed identity; `q_zero` proves the constant-count convention directly |
| 1186 | `A = a0*a4 - 4*a1*a3 + 3*a2^2` | `quarticA : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ` |
| 1187 | `B = -a0*a2*a4 + a2^3 + a0*a3^2 + a1^2*a4 - 2*a1*a2*a3` | `quarticB`, all operations in `ℤ` |
| 1188 | `I = A^3 - 27*B^2` | `quarticI`, all operations in `ℤ` |
| 1194 | `a_n = q(n)` | `qA`, `qB`, `qI` substitute actual integer-cast counts, not a universally quantified sequence |
| 1196 | `A(a_(n-1),a_n,a_(n+1),a_(n+2),a_(n+3)) > 0` for `n ≥ 230` | `q_quarticA_pos (n : ℕ) (hn : 230 ≤ n) : 0 < qA n` |
| 1197 | Same strict B inequality for `n ≥ 272` | `q_quarticB_pos (n : ℕ) (hn : 272 ≤ n) : 0 < qB n` |
| 1198 | Same strict I inequality for `n ≥ 267` | `q_quarticI_pos (n : ℕ) (hn : 267 ≤ n) : 0 < qI n` |

For **each** substitution, the ordered arguments are exactly
`(q (n-1), q n, q (n+1), q (n+2), q (n+3))`.
All size variables are natural numbers; every hypothesis is an inclusive lower
bound, hence `n ≥ 1`. The sole natural subtraction is the size index `n - 1`,
which agrees with ordinary predecessor throughout every stated range. Counts
are cast into integers **before** evaluating any invariant. In particular,
negative terms cannot be erased by truncated natural subtraction.

These are strict positivity, not weak nonnegativity, log-concavity, or
real-rootedness statements. The final source conjecture does not assert
leastness of these thresholds; no minimality conclusion was added. All three
source clauses are encoded, each with its own explicit `sorry` proof body.
They remain unproved conjectures, not verified positivity theorems.

### Partition semantics and nonvacuity

Before writing, inspected the accepted
`Proofs/Sorry/Mining/Enumerative/PartitionClaims.lean`, particularly
`PowerPartitions`, `MaryPartitions`, their cardinalities, and support proofs.
Its m-/q-ary power-of-base partitions are **not** `q(n)` here. The shared
standard representation is reused, not a copied lookalike structure.

Mathlib `Nat.Partition n` consists of `parts : Multiset ℕ`, positivity of every
part, and `parts.sum = n`. Order is quotiented by the multiset, multiplicity is
normally allowed, and `parts.Nodup` excludes it here. Thus this is partitions
of an integer, not partitions into a prescribed number of parts; it is
unlabelled, unordered, and strict in the distinct-part sense. There is exactly
one empty partition of 0. A subtype adds no new multiplicities: proof
irrelevance identifies witnesses for the same partition.

`q_eq_distincts_card` formally connects the subtype cardinality to the existing
`Nat.Partition.distincts n` finset (`univ.filter parts.Nodup`). No recurrence
or quotient with an unverified equivalence relation replaces the count.
`distinctPartitions_nonempty` uses the one-part partition, or empty partition
at zero; `q_pos` follows at every size. `q_zero` and `q_one` prove counts 1 using
mathlib's unique-partition instances. These five support theorems are
independent of the conjectural admissions.

## Documentation-directed API discovery

`command -v leandoc` returned `/home/exedev/go/bin/leandoc`; it is available.
`leandoc --help` returned the JSON object `{"mode":"miss","matches":[]}`,
so this binary treats that argument as a query rather than a help option.
Queries below were interpreted as objects with `mode`, `matches`, and optional
`candidates`, never as result arrays.

* Concept query `partitions distinct parts finite cardinality` returned search
  hits including `Nat.Partition.distincts` and `Nat.Partition.oddDistincts`.
* Follow-up exact lookups: `Nat.Partition`, `Nat.Partition.distincts`,
  `Nat.Partition.indiscrete`, and `Fintype.card_subtype`. They exposed the actual
  multiset structure, finiteness instance, `univ.filter Nodup`, singleton
  construction, and the subtype-cardinality bridge.
* Exact `Nat.Partition.partition_zero_parts`,
  `Nat.Partition.partition_one_parts`, and `Nat.Partition.indiscrete_parts`
  hits had **null signatures/bodies**. These were settled by actual compiler
  probes, not inferred from names.
* After the first support-proof error, concept query `multiset filter nodup`
  exposed `Multiset.nodup_singleton`; exact lookups of that name and
  `Multiset.Nodup.filter` followed. The latter metadata again lacked a
  signature. Focused source inspection and the successful compiler probe
  established its parameter order.

The first combined documentation call spilled to
`/tmp/yah/spill/01a17150-ed55-71aa-ab8a-e84987b5d2e7/bash-DJlHwfo.txt`;
its retained JSON was summarized with `jq`, not fetched again. Focused source:
`.lake/packages/mathlib/Mathlib/Combinatorics/Enumerative/Partition/Basic.lean`
(structure, `indiscrete`, unique zero/one instances, `Fintype`, `distincts`),
and `.lake/packages/mathlib/Mathlib/Data/Multiset/Filter.lean:438`.
An attempted second file `Data/Multiset/Nodup.lean` did not exist; the scoped
search returned exit 2 while still locating `Nodup.filter` in `Filter.lean`.
No broad repository search was needed.

Successful probe signatures included:

```lean
Nat.Partition.partition_zero_parts (p : Nat.Partition 0) : p.parts = 0
Nat.Partition.partition_one_parts (p : Nat.Partition 1) : p.parts = {1}
Nat.Partition.indiscrete_parts {n : ℕ} (hn : n ≠ 0) :
  (Nat.Partition.indiscrete n).parts = {n}
Fintype.card_subtype {α : Type u} [Fintype α] (p : α → Prop)
  [Fintype {a // p a}] [DecidablePred p] :
  Fintype.card {x // p x} = (Finset.univ.filter p).card
Multiset.Nodup.filter {α : Type u} (p : α → Prop) [DecidablePred p]
  {s : Multiset α} : s.Nodup → (Multiset.filter p s).Nodup
Multiset.nodup_singleton {α : Type u} (a : α) : ({a} : Multiset α).Nodup
```

## Incremental compiler checks, diagnostics, and final results

All Lean checks ran as bounded background `tool_task` calls with 240-second
timeouts, in the assigned workspace, using `lake env lean -DautoImplicit=false`.
The module itself also explicitly sets `autoImplicit false`. Toolchain file:
`leanprover/lean4:v4.33.0-rc1`.

1. `/tmp/DongJiProbe.lean` checked the partition/cardinality signatures and a
   small singleton-support proof. Exit **1**: the attempted term
   `Multiset.nodup_singleton.filter _` failed with
   `Unknown constant Multiset.nodup_singleton.filter`. Its signature requires
   the singleton element explicitly. Log: `/tmp/DongJiProbe.log`.
2. First module compile, log `/tmp/DongJiClaims-first.log`, exit **1**.
   A trial `simp [Nat.Partition.indiscrete, Nat.Partition.ofSums]` left
   `(Multiset.filter (fun x => ¬x = 0) {n}).Nodup` unsolved. Its downstream
   provisional axiom reports consequently included `sorryAx`; **that failed
   run is not evidence of admission-free support**.
3. Local repair supplied the actual lemma with explicit arguments:
   `Multiset.Nodup.filter _ (Multiset.nodup_singleton n)`.
   Exact command (run with pipefail and `tee` to retain output):

   ```sh
   set -o pipefail; lake env lean -DautoImplicit=false \
     Proofs/Sorry/Mining/Enumerative/DongJiClaims.lean \
     2>&1 | tee /tmp/DongJiClaims-repair.log
   ```

   Exit **0**, no errors; exactly three expected `declaration uses sorry`
   warnings, at the three conjecture declarations. All support axiom reports
   now exclude `sorryAx`.
4. `/tmp/DongJiFinalAudit.lean` is the exact module text followed by `#check`
   for the multiset helpers and `#print` of `DistinctPartitions`, `q`, all six
   invariant/substitution definitions, and all three conjectures. Command:

   ```sh
   set -o pipefail; lake env lean -DautoImplicit=false \
     /tmp/DongJiFinalAudit.lean 2>&1 | tee /tmp/DongJiFinalAudit.log
   ```

   Exit **0**. The printed types confirmed precisely:

   ```lean
   q_quarticA_pos : ∀ (n : ℕ), 230 ≤ n → 0 < qA n
   q_quarticB_pos : ∀ (n : ℕ), 272 ≤ n → 0 < qB n
   q_quarticI_pos : ∀ (n : ℕ), 267 ≤ n → 0 < qI n
   ```

   Each printed body was `fun n hn => sorry`. Printed definitions confirmed
   the exact signs, powers, five size indices, `ℤ` result types, and actual
   subtype-cardinality `q`. There are no phantom implicit parameters.

### Transitive axiom audit for every theorem

The module retains `#print axioms` for all eight theorem declarations.
Successful module and final-audit runs agree:

| Theorem (namespace omitted) | Complete axiom set |
|---|---|
| `q_eq_distincts_card` | `propext, Classical.choice, Quot.sound` |
| `distinctPartitions_nonempty` | `propext, Classical.choice, Quot.sound` |
| `q_pos` | `propext, Classical.choice, Quot.sound` |
| `q_zero` | `propext, Classical.choice, Quot.sound` |
| `q_one` | `propext, Classical.choice, Quot.sound` |
| `q_quarticA_pos` | `propext, sorryAx, Classical.choice, Quot.sound` |
| `q_quarticB_pos` | `propext, sorryAx, Classical.choice, Quot.sound` |
| `q_quarticI_pos` | `propext, sorryAx, Classical.choice, Quot.sound` |

No added axioms, `native_decide`, or external oracle is used for the five
proved supports. Exactly three explicit proof holes remain, deliberately.
Compilation of the admitted conjectures does not prove their conclusions.

## Exact bounded experiment and source-example check

This separate Python calculation is **not a Lean proof**, not an evaluation of
the noncomputable Lean cardinality, and not a substitute definition of `q`.
It tests the semantics, signs, shifts, strictness, and boundary values.
Subsets of `{1,...,N}` correspond informally and bijectively to distinct-part
partitions of sizes ≤ N: each allowed part can be selected at most once and
no larger positive part can occur. Descending-index updates implement that
finite subset count with Python's exact integers. A formal Lean proof of the
DP/cardinality equivalence is not supplied or required by the claims.

Executed with `python3 - <<'PY'` (exit **0**), complete reproducible code:

```python
from itertools import combinations
parts9 = sorted((s for k in range(10) for s in combinations(range(1, 10), k)
                 if sum(s) == 9), reverse=True)
print('distinct partitions of 9:', parts9)
print('q(9) =', len(parts9))
assert len(parts9) == 8
printed = [(9,), (8,1), (7,2), (6,3), (6,2,1), (5,3), (5,2,1), (4,3,2)]
print('source example malformed entries:', [s for s in printed if sum(s) != 9])
N = 503
q = [1] + [0] * N
for part in range(1, N + 1):
    for n in range(N, part - 1, -1):
        q[n] += q[n - part]
assert q[:2] == [1, 1] and q[9] == 8
print('q(0..9):', q[:10])
def invariants(n):
    a0, a1, a2, a3, a4 = q[n-1:n+4]
    A = a0*a4 - 4*a1*a3 + 3*a2**2
    B = -a0*a2*a4 + a2**3 + a0*a3**2 + a1**2*a4 - 2*a1*a2*a3
    return A, B, A**3 - 27*B**2
for j, (name, cutoff) in enumerate([('A',230), ('B',272), ('I',267)]):
    failures = [n for n in range(cutoff, 501) if invariants(n)[j] <= 0]
    print(name, 'cutoff', cutoff, 'through 500, failures:', failures)
    print(name, 'at cutoff-1:', invariants(cutoff-1)[j])
    print(name, 'at cutoff:', invariants(cutoff)[j])
    assert not failures
```

Observed output:

```
distinct partitions of 9: [(9,), (4, 5), (3, 6), (2, 7), (2, 3, 4), (1, 8), (1, 3, 5), (1, 2, 6)]
q(9) = 8
source example malformed entries: [(5, 3), (5, 2, 1)]
q(0..9): [1, 1, 1, 2, 2, 3, 4, 5, 6, 8]
A cutoff 230 through 500, failures: []
A at cutoff-1: -38731505876
A at cutoff: 1524915652000
B cutoff 272 through 500, failures: []
B at cutoff-1: -3338343557197172792
B at cutoff: 78009851911057862200
I cutoff 267 through 500, failures: []
I at cutoff-1: -220364919982282398225048306389234663424
I at cutoff: 6167106456720870242150415091465643150848
```

The TeX example's `(5,3)` and `(5,2,1)` both sum to 8, not 9. The two missing
size-9 partitions are `(5,4)` and `(5,3,1)`. Both defects are recorded rather
than silently redefining the class to match the list. Its numerical `q(9)=8`
is correct. This experiment checks only the displayed finite ranges and
predecessor values; **no unbounded positivity or cutoff minimality is inferred**.

## Remaining obligations

Prove each of the three conjectured unbounded strict inequalities for the
actual class count. Their entire mathematical proofs are still the explicit
`sorry` bodies. The faithful statements and the five independent kernel-checked
support theorems are complete; no claim is made to have proved the final
conjecture, formalized Euler's product/odd-part identity, or formalized the
bounded Python experiment.
