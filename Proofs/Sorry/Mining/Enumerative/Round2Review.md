# Round 2 integrated review and validation

## Outcome and scope

**PASS for source fidelity, elaboration, admission accounting, preservation,
and bounded exact experiments. No universal positivity proof is claimed.**

This continuation selects exactly one new primary paper, Dong–Ji,
*Higher Order Turán Inequalities for the Distinct Partition Function*,
[arXiv:2303.05243v1](https://arxiv.org/abs/2303.05243v1), 9 March 2023.
Selection follows the accepted `F-unselected-Dong-Ji` frontier and Roy's actual
`[Dong]` citation, not an unrelated metadata search. No second primary was
retrieved. The later journal version was not inspected. Bounded empty OpenAlex
reference/citer results are retained as retrieval limits, not absence evidence.

The complete 1,294-line, 72,493-byte source inventory is in
[DongJiInventory.md](DongJiInventory.md). SHA-256:
`d235195335f1ba8d7677d8a2e5415c354f1cbf70eb6768433ba9d085d7b31a64`.
All prose prompts and historical conjectures remain visible, with reported
resolutions distinguished from supplied formal proofs. The inventory's final
JSON block is the source reader's **suggested pre-integration records**. In the
accepted cumulative manifest the same final three-clause conjecture is split
into three one-declaration records; none of its clauses remains merely blocked.
The other seven groups remain `blocked` for the documented formalization or
statement-recovery reasons, **not necessarily mathematically open**.

## Independent source-to-Lean challenge

A separate read-only reviewer inspected the exact formalizer output and
original retained primary text (126–139 and 1183–1201), independently inspected
mathlib's actual partition definitions/finite instances, and ran the actual
compiler, a separate definition/signature probe, and the documented Python
finite check through 500. It reported **no actionable defects** in
`DongJiClaims.lean` or `DongJiLeanChecks.md`. It did not review the manifest or
later Sage artifact; those were checked by integration separately.

The reviewer verified the Lean SHA-256
`78620c53f8656978c06a652e555b2b0792d9c22abc3a33b73825ff801ebc16c1`
and the primary hash above. Its actual compile exited 0 with exactly the three
expected `sorry` warnings at 88:8, 92:8, 96:8. Review logs were retained as
`/tmp/DongJiIndependentReview.log`, `/tmp/DongJiIndependentProbe.log`, and
`/tmp/DongJiIndependentExperiment.log`.

### Meaning and nonvacuity

`DistinctPartitions n` is the subtype of **actual `Nat.Partition n`** whose
multiset of positive parts has no repetitions. It counts unordered partitions
**of n**, not ordered compositions or partitions into n parts. `q` is its finite
cardinality; no arbitrary sequence parameter stands in for the source count.
A proved bridge identifies it with mathlib's `Nat.Partition.distincts n`.
The five independently proved supports include nonemptiness for every n,
positive q, and q(0)=q(1)=1. They do not depend on any new conjecture.

All three formulas have the exact original signs and coefficients, including
`I=A^3-27*B^2`, and use exactly the window
`(q(n-1),q(n),q(n+1),q(n+2),q(n+3))`. Counts are cast to integers before
subtraction. The guarded natural index n-1 cannot truncate in the stated tails.

| Original final clause | Declaration in `Mining.Enumerative.DongJiClaims` | Exact type condition | Proof status |
|---|---|---|---|
| §6, line 1196 | `q_quarticA_pos` | 230 ≤ n → 0 < qA n | explicit `sorry` |
| §6, line 1197 | `q_quarticB_pos` | 272 ≤ n → 0 < qB n | explicit `sorry` |
| §6, line 1198 | `q_quarticI_pos` | 267 ≤ n → 0 < qI n | explicit `sorry` |

These are three clauses of **one source conjecture**, not three independently
discovered conjectures. No source-attributed leastness is added. Historical
k-regular minimum cutoffs, by contrast, retain their leastness obligation in
the inventory and are not weakened to sufficient bounds.

The printed q(9) example contains (5,3) and (5,2,1), both of size 8; it omits
(5,4) and (5,3,1). This source error is recorded rather than copied into the
class definition or silently repaired as if the source had printed a correct
list. The printed count q(9)=8 agrees with actual enumeration.

## Actual integrated checks

All commands below were run in the integration workspace using bounded
`tool_task`; failures were not hidden by pipelines. Successful piped commands
used `set -o pipefail`.

### Lean and transitive admissions

```sh
lake env lean -DautoImplicit=false Proofs/Sorry/Mining/Enumerative/PartitionClaims.lean
lake env lean -DautoImplicit=false Proofs/Sorry/Mining/Enumerative/DongJiClaims.lean
```

Both exited 0. Logs: `/tmp/enumerative-round2-old-lean.log` and
`/tmp/enumerative-round2-new-lean.log`. All theorem axiom reports were inspected:

| Module | Theorems | Independent of `sorryAx` | Depending on `sorryAx` |
|---|---:|---:|---:|
| unchanged PartitionClaims | 18 | 16 | 2 |
| new DongJiClaims | 8 | 5 | 3 |
| total | 26 | 21 | 5 |

All five new supports have exactly `{propext, Classical.choice, Quot.sound}`;
all three new conjectures additionally have `sorryAx`. The old proved
`not_maryTableClaim` remains independent of admissions. The two old admissions
are exactly `square_table_conjecture` and `powerPartition_minimalCutoffs`.
Elaboration with these admissions is not proof completion.

### Exact Sage checks, including old regression

```sh
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/Experiments.py
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/DongJiExperiments.py
```

Both exited 0 in Sage 10.9. Logs: `/tmp/enumerative-round2-old-sage.log` and
`/tmp/enumerative-round2-new-sage.log`.
The old regression retained its 217 small-object comparisons, 31,375 square
pairs, binary (1,1) counterexample, and previous finite cutoff observations.
New exact descending-product DP computes q(0)..q(2003). Actual Sage partition
iteration and exact `ZZ[x]` coefficients independently agree for n=0..35;
hand-enumerated empty and small objects also agree. The new integrated run
reported no mismatches and total internal elapsed time 0.250177 seconds.

| Invariant | Executed positive claimed range | Last nonpositive within 1..2000 | Claimed-range failures |
|---|---|---:|---:|
| A | 230..2000 | 229 | 0 |
| B | 272..2000 | 271 | 0 |
| I | 267..2000 | 266 | 0 |

Exact negative predecessor/positive boundary values, zeros, count windows,
interpreter identity, API queries and timing diagnostics are retained in
[DongJiExperiments.md](DongJiExperiments.md) and its executable companion.
The new script hash is
`ea17d99f958ac2c40c68c71a838605e16124457a171121397f0028a4c3310d9f`.
The sequence-to-cardinality equivalence is mathematically explained, but no
universal Lean DP/counting equivalence or finite Lean certificate is supplied.
Neither the checks through 2000 nor the reviewer's checks through 500 prove
anything about larger centers or the universal conjecture.

### Preservation and real schema validation

`Round2Validate.py` ran successfully against both complete compiler logs and
the retained source. It verified all seven old nonmanifest artifacts byte for
byte, all 13 old claim records and the old paper record unchanged, exact new
Lean hash/source hash/line count, exactly 26 theorem axiom reports, exactly 5
admissions, and exactly 23 cumulative claim records. This is an extra audit,
**not a replacement schema checker**.

The actual repository authority was also run:

```sh
python Programs/ConjectureMining/ledger.py --repo "$PWD" validate --json
```

It exited 0 with `diagnostics: []`. It finds **three manifests repository-wide**;
its cross-team status counts are not this subtree's claim counts. Our accepted
schema uses only existing top-level/paper/claim/edge/frontier/check keys. This
subtree now has two paper records and 23 claim records: **5 formalized_sorry,
1 refuted, 17 blocked**. Of these, the new paper contributes 3 admitted precise
clauses and 7 blocked historical/prose/incomplete-restatement groups.
The 21 admission-free theorem facts include support lemmas; this manifest
tracks source claims and does not rebrand them all as proved conjectures.

## Remaining work and round-3 handoff

1. Prove the three unbounded positivity tails; control cancellation in invariant
   asymptotics rather than assuming q-level estimates directly preserve signs.
2. Reuse `DongJiClaims.q` and its existing subtype/bridge; establish a universal
   Lean equivalence to the product/DP before using machine computation as a
   formal counting certificate.
3. The unified k-regular cutoff request is a methodological prompt, not a
   printed all-k formula. Craig–Pun's exact bibliography entry at line 1228 is
   an evidenced next-primary lead, still uninspected.
4. Chen's spt claim needs its exact original definition and inequality family
   recovered from the bibliography lead at line 1222. Do not infer an open I_p
   case from Dong–Ji's omission of a displayed I_p result.
5. Roy's fractional-partition and sign/domain blockers remain unchanged. No
   editorial variant has been attributed to Roy as the original statement.

Concrete actions, source locators, retrieval limits and explored/blocked status
are preserved in the cumulative `manifest.json` frontier and
[Round2Research.md](Round2Research.md). Only the owned Enumerative subtree was
changed; no root configuration or other team's source was edited.
