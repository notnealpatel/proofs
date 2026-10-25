# ROUND4 final review and execution record

## Scope and final counts

This is the close of **ROUND4 only**, continuing the accepted Craig–Pun frontier.
Exactly one new primary was selected and fully inspected: Heim–Neuhauser,
*Inequalities for k-regular partitions*, DOI **10.1007/s40993-025-00684-0**,
publisher 12:3 (2026), online 18 December 2025. All ten pages and all 27
references were read. `Round4Research.md` and `HeimNeuhauserInventory.md`
preserve source version, exact locations, primary evidence, limitations,
semantic deduplication, complete claim inventory and unencoded support facts.
No fallback primary or additional discovery round was selected.

The new ledger has **six source-local conjecture occurrences: one new
conjecture and five historical duplicates**. Established BO classifications,
the conditional corollary, finite observations, and a false printed historical
formulation remain explicitly inventoried rather than mislabeled as new open
conjectures. The cumulative ledger has **four papers, 51 claims**:
**21 formalized_sorry, 15 blocked, 14 duplicate, one refuted, zero proved**.
The old 45 records retain their IDs, statements, locations, kinds and note
prefixes. Only H1's encoding status is recovered, with explicit provenance;
CP-T-d2-k2 receives a literature-resolution note without a proof-status upgrade.

The mathematical batch adds **17 named theorems**:

| New component | Named theorems | Direct admissions | Additional admission-dependent | Admission-free |
|---|---:|---:|---:|---:|
| HeimNeuhauserClaims | 13 | 6 | 7 | 0 |
| Exact original H1 tail wrapper in Round4Checks | 1 | 0 | 1 | 0 |
| Round4Bridge support | 3 | 0 | 0 | 3 |
| **New batch** | **17** | **6** | **8** | **3** |

`HeimNeuhauserClaims` also has 18 definitions; all 31 local named declarations
were axiom-audited. The cumulative theorem audit is **69 = 34 admission-free +
23 direct admissions + 12 additional admission-dependent**. The three support
results close one unpaid bridge: a genuine real quadratic is hyperbolic iff
its discriminant is nonnegative, the exact degree-two Jensen expansion, and
its specialization to actual k-regular partition counts as weak log-concavity
at center shift+1. All three use only `propext`, `Classical.choice`, `Quot.sound`.
**Zero new source conjectures are proved.** Importing an admitted module is not
itself dependence on an admission; transitive `#print axioms` establishes the
distinction here.

## Independent final source-to-code review

A separate read-only reviewer inspected the original full publisher PDF and
verified that fresh extraction byte-matched the retained text. It compared
the source directly against the actual definitions, statements, bridge and
H1 wrapper, accepted count representation, inventory, manifest and execution
logs—not merely the writer's summary. All 39 frozen snapshot hashes matched.
The reviewed manifest SHA256 was
`2b98a18ebd412559104b6e2637b022aab869231f3944b3ecde2a48a7ee358054`;
subsequent manifest edits append completion evidence only, not mathematics.

**Verdict: no actionable acceptance-changing defects found.** Specifically:

* Actual finite unordered partitions of n have no part divisible by k;
  allowed parts may repeat. Distinct-part and bounded-multiplicity classes
  are not falsely identified with this object class.
* Table1 preserves the infinite k2 failure family, equality/failure/residual
  strict-success clauses, sorted domain and symmetric min/max extension.
  The abstract's iff k>=10 is retained.
* The new conjecture quantifies over **every k>=30**, with **least inclusive
  center cutoff26** and a global tail, not an observed finite last failure.
  It does not claim30 is the least parameter threshold.
* The printed ordinary `n>=25 or even` iff remains a definition, not an
  admitted theorem. At25, `1958^2 - 1575*2436 = -2936`. The separately labeled,
  consistent odd1..25 exception assertion remains admitted. Its derived
  wrapper recovers exactly the original H1 **n>25**, retaining history.
* The conditional corollary retains its conjectural hypothesis; below26 it
  compares all three neighbors via actual-count agreement below k.
* The bridge has weights1,2,1, integer signed inequalities, center n+1,
  positive actual leading count and repeated real roots allowed. It does not
  rely on a degree-drop or simple-root shortcut.
* Every explicit conjecture/historical clause was retained. The six new
  ledger occurrences are one new conjecture plus five semantic duplicates.
* A211480 is a genuine scoped fresh conjecture seed with canonical revision,
  offset and source hash, not another selected paper or proved result.

The reviewer independently checked old-record preservation and proof counts,
but **did not independently recompile or rerun experiments**: its execution
assessment uses the parent's actual final logs. This review establishes
neither infinite tails nor literature-wide novelty nor full inspection of
the separately cited Craig–Pun conference primary.

Reviewed mathematical SHA256 hashes (unchanged after review):

```text
HeimNeuhauserClaims.lean f72a8946ff2ba0d2b64efdf2fe28abd6981432e4b9fd759259e517cc2f6d7a5d
Round4Bridge.lean         173b0b100db17ea13cd8c92aea1354398677c338385ab52fae39b6fc4ab4756a
Round4Checks.lean         035c018c9095a5f3527bfa6be03f8fe7d9e0992425601148d3777b835e8a31b2
HeimNeuhauserChecks.lean  4b68460f8386711577866a343e06ded25f953da51627b4cdb771afe536558837
CraigPunClaims.lean      f9b01eb34baadf3e3302dc1d7f5e5dd4da8fd1977089ba27600f0896fc609b7c
```

## Actual integrated Lean execution and corrected failures

Lean **4.33.0-rc1**, with `-DautoImplicit=false`. The parent compiled the actual
integrated files in dependency order, initially using
`LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" lake env lean` and temporary
source-local dependency oleans. Final logs are:

```text
/tmp/r4-final-partition.log
/tmp/r4-final-dongji.log
/tmp/r4-final-craigpun.log
/tmp/r4-final-heim.log
/tmp/r4-final-bridge.log
/tmp/r4-final-round3.log
/tmp/r4-final-heimchecks.log
/tmp/r4-final-round4.log
```

All eight final invocations exited0. Exactly23 expected direct-sorry warnings
occur across the source modules; no unexpected final warning or error. The
checks include20 HN data/domain examples and six quadratic/boundary probes.
The theorem audits are consumed by `Round4Validate.py`, not inferred from
successful elaboration alone.

The first parent `Round4Checks` attempt failed only at the constant-sequence
smoke example: an `apply` did not identify the cast-normalized polynomial.
The correction proves the explicit literal quadratic and finishes with
`simpa using h`. The changed checks file was actually recompiled, exit0;
`/tmp/r4-initial-round4-failed.log` remains diagnostic evidence, not a passed
run. Earlier writer-local failed attempts and fixes remain in
`HeimNeuhauserLeanChecks.md` and `Round4BridgeChecks.md`; they are not final
audit evidence. No mathematical file changed after the corrected final runs.

## Exact Sage evidence and corrected experiment failure

Executed command:

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/Round4Experiments.py
```

Final exit0, **Sage10.9**, **2.912853 seconds** for the extension; complete output
`/tmp/r4-final-experiments.log`, ending `status=PASS`. This includes the source
script's independent literal small partitions and 1,530 published cells.
The source objects include the unique empty partition and explicit k2,size4
partitions `[3,1]` and `[1,1,1,1]`.

Executed finite ranges, all exact integer arithmetic:

* Literal ordinary partitions agree with DP through26; literal allowed-part
  filtering agrees for k2..8,n0..12.
* Every one of1,530 published table cells k2..35,centers1..45 agrees.
* Independent divisor recurrence agrees with allowed-part DP for
  k0,2,3,4,10,29,30,100 and n0..150; k0 is an experimental ordinary convention.
* **231,660 regular sorted pairs**: k2..100,a2..40,b=a..80, plus
  k2,a2,b2..500; ordinary comparison pairs also agree with the encoded BO rows.
* Full counts k2..100 through1001 support center comparisons1..1000.
  No stability counterexample for k30..100,centers26..1000; all these tested
  k have exactly the positive odd1..25 failures within that window.
* Failure at ordinary25 is exact signed difference **-2936**; nonsymmetric
  reading is challenged by k10,(6,2), where both products/counts equal22.
* Independent A211480 enumerations agree n0..100. The entry's separate stale
  minus-sign floor formula fails at1; it is not used to define the conjecture.

The first parent extension run failed because its Lean-row parser treated the
symbolic k9 `OrdinaryFailureRow a b` reference as empty. The source row was
already correct; the parser was corrected to resolve that alias. The complete
script was then actually rerun and passed. Retained failed log:
`/tmp/r4-initial-experiments-failed.log`. This was a parent experimental
parser defect, **not** a mathematical counterexample or silently altered source.

Finite last-failure-plus-one outputs are explicitly experimental candidates,
not certified global minima. No bounded calculation proves an infinite tail,
universal table classification, hyperbolicity in all degrees, or least cutoff.

## Preservation, final validation and next frontier

`Round4Validate.py` checks all24 accepted nonmanifest artifacts byte-for-byte;
old validator snapshots remain unchanged. It reconstructs and verifies the
accepted graph/check/frontier prefixes, allowing only the explicit H1 encoding
recovery, CP-k2 appended resolution note and explored-action suffixes. It also
checks the exact primary PDF hash/size,69 theorem audits, source/support
separation, diagnostics, exact experiment markers, actual ledger output and
claim preservation in the actual merged ledger. Generated source-local oleans
are excluded from the final batch. Normal Lake build evidence and final
post-manifest validation results are appended below after execution.

Durable next actions are in the manifest's R5 frontiers: prove the k>=30
infinite tail; certify actual-count-to-algorithm equivalence; recover the
ordinary endpoint directly from DeSalvo–Pak when another primary is allowed;
prove full BO classifications; or formalize A211480's actual signed-box
triple/three-positive-part equality. The quadratic Jensen bridge is closed;
Euler odd/distinct cardinality and analytic tails remain unpaid. No new
primary was fetched to pursue these future actions.

## Normal canonical Lake build (finalization execution)

This additional check did **not** rely on the custom source `LEAN_PATH`:

```sh
env -u LEAN_PATH lake build \
  +Sorry.Mining.Enumerative.HeimNeuhauserClaims \
  +Sorry.Mining.Enumerative.Round4Bridge \
  +Sorry.Mining.Enumerative.HeimNeuhauserChecks \
  +Sorry.Mining.Enumerative.Round4Checks
```

**Exit0: `Build completed successfully (8699 jobs).`** All four new canonical
module targets were freshly built: HN7.7s, bridge9.0s, HNchecks6.6s,
Round4checks4.8s. The accepted Dong–Ji/CP dependencies also built successfully.
Exactly21 expected sorry warnings occur (3Dong–Ji,12CP,6HN), with no errors or
unexpected warnings. The normal Lake root option is `autoImplicit=false`.
Full actual output: `/tmp/r4-final-canonical-lake.log`.

Direct byte comparisons against the assigned accepted base verified unchanged:

```text
lakefile.toml       cd24c37113e60ad8197335fcc27a02a20900889624c1f619170366891f89e23e
lake-manifest.json  948a91a6b3c52e0b640d0dadc1bf84cf967403244ac590c162c005c2544a439e
lean-toolchain      02f25adee7c1d6bf2e95b7b5b13f45b9892c7dd53ef470d5372ac60bda3df023
```

No source-local `.olean`, `.ilean` or `__pycache__` remains in the Enumerative
subtree. Ordinary ignored `.lake` build outputs are standard test artifacts,
not source deliverables. No root configuration change was made.

## Reproducing the final evidence supplement

After the **last manifest edit**, run actual ledger validation and merge,
then the supplement on their actual outputs and the previously executed logs:

```bash
python3 Programs/ConjectureMining/ledger.py --repo "$PWD" validate --json \
  > /tmp/r4-final-ledger.json &&
python3 Programs/ConjectureMining/ledger.py --repo "$PWD" merge \
  --output /tmp/r4-final-merged.json &&
python3 Proofs/Sorry/Mining/Enumerative/Round4Validate.py \
  --lean-log /tmp/r4-final-partition.log \
  --lean-log /tmp/r4-final-dongji.log \
  --lean-log /tmp/r4-final-craigpun.log \
  --lean-log /tmp/r4-final-heim.log \
  --lean-log /tmp/r4-final-bridge.log \
  --lean-log /tmp/r4-final-round4.log \
  --semantic-log /tmp/r4-final-round3.log \
  --semantic-log /tmp/r4-final-heimchecks.log \
  --semantic-log /tmp/r4-final-round4.log \
  --experiment-log /tmp/r4-final-experiments.log \
  --ledger-log /tmp/r4-final-ledger.json \
  --merged /tmp/r4-final-merged.json \
  --source /tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/fetch-1792908848742-2c0855c.pdf \
  --lake-log /tmp/r4-final-canonical-lake.log
```

The supplement's first actual run already passed, without any failure or
required repair. It was then extended to consume/check the normal Lake log
and additional cleanup markers. The final chained run above is the
post-completion-manifest execution, not a substituted schema-only check.

### Final observed result (after the last manifest edit)

**All three commands in the final chain exited0.** No supplement failure
was encountered. Actual ledger validation output:

```json
{
  "diagnostics": [],
  "manifest_count": 3,
  "status_counts": {
    "blocked": 32,
    "duplicate": 17,
    "formalized_sorry": 48,
    "proved": 0,
    "refuted": 1
  }
}
```

These are repository-wide counts across three team manifests, not the
Enumerative-only51claim totals above. Actual final supplement output:

```text
PASS normal Lake canonical module build: four new modules,21 expected sorry warnings only
PASS all24 accepted nonmanifest artifacts byte-identical, old round validators preserved
PASS old45 claim IDs/text/kinds/locations/history retained; only1 explicit recovery and1 status-note append
PASS accepted graph/check/frontier history retained with explicit explored-action suffixes
PASS source PDF exact hash/281673 bytes; four cumulative fully inventoried papers
PASS theorem axiom audit: 69 theorems; 34 admission-free; 23 explicit admissions; 12 additional dependent
PASS source/support theorem separation: new source 13 ; bridge 3 independent
PASS actual compiler/semantic/finite experiment logs and actual ledger validate+merge consumed
PASS local source-claim statuses: {'formalized_sorry': 21, 'refuted': 1, 'blocked': 15, 'duplicate': 14}
This supplement establishes neither universal source conjectures nor semantic fidelity by itself.
```

Final manifest SHA256: `ad2488cdc7e5671e8397875a7d6375110ae7041298f477269154191914c8bd0b`.
No manifest edit followed this successful validation/merge. All mathematical
files remain byte-identical to the independently reviewed hashes above.
ROUND4 finalization is closed; universal mathematical admissions and the
explicit future research frontiers remain, not unexecuted batch checks.
