# Round 3 outcome — bounded continuation

## Status and scope

Bounded Round3 finalization is complete, subject to the successful final gate
recorded in `Round3Finalization.log`. Integrated compilation, independent
source review, corrected audit provenance and local consistency checks are
separate evidence layers. The exact final manifest and human-evidence hashes
are recorded by the local validator. No new discovery or Round4 work was done
during finalization.

Work continues the accepted Round2 frontier at base
`717ac364c4ec1877ea21c1cd3777f1f8dce4541e`. Retained batch changes are confined to
`Proofs/Sorry/Mining/NumberTheory/`; no root build configuration, accepted Lean
object or prior audit was changed. `manifest.json` alone updates accepted content,
by setting round3 and appending cumulative array entries without altering their
accepted prefixes. `Round3Baseline.json` preserves the accepted artifact hashes
and canonical JSON-prefix hashes. The snapshot-specific `Round2Validate.py`
remains byte-for-byte intact; it is not claimed to validate the enlarged ledger.
No autonomous Round4 is started.

## Mathematical results

| Layer | Round3 delta | Cumulative |
|---|---:|---:|
| Named, proved support theorems excluding transitive `sorryAx` | **23** | **69** |
| Intentional source assertions with admitted proofs | **4** | **26** |
| Inventoried source rows | **20** | **51** |
| Fully inspected selected papers | **1** | **3** |
| Mathematically new OEIS seeds | **0** | **2** |

The 51 cumulative inventory rows have statuses **26 formalized_sorry,
5 duplicate,20 blocked**. The new paper contributes4/2/14 respectively.
`blocked` includes explicitly labeled historical-resolved, conditional,
polarity-free and qualitative items: it does not mean20 presently open problems.
No source conjecture was proved or refuted in this round.

### Actual graph paths: 15 new proofs

`GraphSupport.lean` imports the accepted graph objects, not parallel substitutes.
For every actual legal finite path it proves prime labels, coprimality of the
label product and each label to the seed, no repeated labels, indexed label
injectivity, and seed-prime exclusion at every reachable node. Seeds need not
be squarefree or prime; path legality supplies positivity. Equal endpoints from
the same seed imply equal label products, permutation of labels, and equal path
lengths. Root-1 paths have their actual level depth, and distinct levels are
disjoint as sets of nodes.

Permutation does **not** assert equality of ordered paths or equality of all
legal-root sets (`equivalentTuples`). No conjectural path-coverage, unique-path,
loop-infinitude or graph-count assertion is used by these proofs. Detailed types,
proof arguments, API diagnostics and boundary probes are in
`GraphSupportAudit.md` and its module/probe logs.

### One selected primary: Booker, arXiv:1107.3318v2

Following the retained graph-reference frontier, the complete available
616-line/26,922-byte primary TeX was read, including footnote, proofs, side clauses
and bibliography. SHA256:
`24e3fe38b64f08461f6925717f6e6a8d00d2603bcf335404e9624062369a24a1`.
`MullinSecondSourceAudit.md` retains the complete20-row source inventory and
source-to-type map. No second new paper was selected or read; journal/v1
comparison and a present-literature status survey are not claimed.

`MullinSecondClaims.lean` reuses accepted `rightmostNode` and
`largestPrimeFactor`. It adds8 independently proved supports: actual label
primality/divisibility/initial value/prefix product; the occurrence of2 before
CV certificates are used and the exclusion of2 from candidate denominators;
Sylvester positivity and equality with its prefix-product recurrence.
Four full-domain source assertions are **stated with intentional `sorry`**:

1. Infinitely many strict descents of the actual largest-factor labels. The
   source asks whether this holds; it is not an established affirmative prediction.
2. Every omitted prime eventually has an exclusion certificate from the
   original Cox–van der Poorten finite parity-character system.
3. Distinct occurring largest-factor primes have natural density0 **relative
   to all primes**, not relative to all integers or merely logarithmic density.
4. Every Sylvester number is squarefree, including the explicit initial2.

CV certificates have actual finite columns (all absent primes at most the target)
and sign products: the−4 row has sign−1 and the known odd-prime discriminant rows
have sign+1. `N≥1` removes the even denominator2 by proved supports. Jacobi agrees
with the source's Kronecker convention on these odd prime denominators. **Unpaid
kernel bridges** remain: character/discriminant identities, finite sign-system/F₂
equivalence and computability, exclusion soundness, and the implication from
admitted universal termination to recursive membership. These are disclosed,
not hidden assumptions or completed proofs. Genuine `ComputablePred`
propositions preserve the two unanswered membership questions without asserting
an arbitrary answer. The generalized modulo-P_i method is not substituted for CV.

### Seed and semantic duplication

Canonical OEIS A000946 was checked directly, including its offset1, largest-factor
recurrence, displayed prefix and b-file. Its orbit is **already represented** by
accepted `rightmostNode`; it is not counted as a mathematically new seed. The
new label/product bridge exposes that correspondence. The four new conjectural
assertions were screened by both identifier and mathematics in `Proofs/` and
`Palomar/`, including accepted graph largest-branch equidistribution and Chua
squarefreeness. Those are different assertions. Nonduplication is qualified by
the inspected corpus/candidates; it is not a general theorem-equivalence decision
or literature-wide novelty claim. Detailed canonical evidence, search commands
and limits are in `Round3SeedAudit.md`.

C2's existing existential finite-seed interpretation and documented source
ambiguity remain unchanged. Seed primes cannot label later edges, union-of-path
coverage is not one covering path, and deterministic recurrence assertions are
not universal assertions about every possible branch.

## Checked evidence

### Integrated Lean compilation and transitive axioms

The bounded `round3-integrated-lean` task exited0. Lean4.33.0-rc1, commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`, Release. Exact command structure:

```sh
lake env bash -c '
export LEAN_PATH=Proofs:$LEAN_PATH
D=Proofs/Sorry/Mining/NumberTheory
lean --version > "$D/Round3LeanVersion.log" 2>&1 &&
lean -DautoImplicit=false -o "$D/EuclidMullin.olean" "$D/EuclidMullin.lean" > "$D/Round3EuclidMullinCompile.log" 2>&1 &&
lean -DautoImplicit=false -o "$D/ChuaSupport.olean" "$D/ChuaSupport.lean" > "$D/Round3ChuaSupportCompile.log" 2>&1 &&
lean -DautoImplicit=false -o "$D/GraphClaims.olean" "$D/GraphClaims.lean" > "$D/Round3GraphClaimsCompile.log" 2>&1 &&
lean -DautoImplicit=false -o "$D/GraphSupport.olean" "$D/GraphSupport.lean" > "$D/Round3GraphSupportCompile.log" 2>&1 &&
lean -DautoImplicit=false -o "$D/MullinSecondClaims.olean" "$D/MullinSecondClaims.lean" > "$D/Round3MullinSecondClaimsCompile.log" 2>&1 &&
lean -DautoImplicit=false "$D/ChuaProbe.lean" > "$D/Round3ChuaProbeCompile.log" 2>&1 &&
lean -DautoImplicit=false "$D/GraphSupportProbe.lean" > "$D/Round3GraphSupportProbeCompile.log" 2>&1 &&
lean -DautoImplicit=false "$D/MullinSecondProbe.lean" > "$D/Round3MullinSecondProbeCompile.log" 2>&1 &&
rm "$D/EuclidMullin.olean" "$D/ChuaSupport.olean" "$D/GraphClaims.olean" "$D/GraphSupport.olean" "$D/MullinSecondClaims.olean"
'
```

All five module logs were inspected, with95 named theorem/axiom
records:69 supports exclude `sorryAx`,26 deliberate source admissions include it.
Exactly26 intentional admission warnings and zero errors; all three probe logs
have zero warnings/errors. Every named theorem has its own `#print axioms`.
The new23 proofs use at most `propext`, `Classical.choice`, `Quot.sound`;
no conjecture hypothesis, new axiom, `native_decide` or enlarged trust mechanism.
All generated `.olean` files were removed after successful checks.

### Exact experiments

The integrated copy was rerun with:

```sh
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/NumberTheory/MullinSecondExperiments.py > Proofs/Sorry/Mining/NumberTheory/Round3MullinSecondExperiments.log 2>&1
```

Exit0, Sage10.9, proof-enabled factorization and integer primality; runtime
0.0017426189733669162s. First6largest labels agree with the primary/canonical OEIS.
All Boolean CV assignments for targets5,11,13,17,19 at prefix6 were enumerated
and found inconsistent. Sylvester indices0..6 were squarefree under exact
factorization. These are bounded observations, not universal proof or
kernel-certified exclusion soundness. Actual Sage/sagedoc and leandoc availability,
initial failed API probes, corrections and successful reruns are documented in
writer audits; failures were not counted as successful evidence.

### Ledger and final independent review

`Round3LedgerTests.log` records12 passing ledger unit tests. Actual cumulative
`ledger.py --repo . validate --json` exited0 with no diagnostics and three
manifests. `merge --output /tmp/numbertheory-round3-frontier.json` exited0; the
derived JSON was parsed as schema_version1,3 manifests and43 frontier entries.
Cross-team status counts are not the NumberTheory-only counts above. The scratch
merge is derived output, not the durable authoritative frontier.

### Independent source-to-code review and reconciliation

`Round3SourceReview.md` preserves the final independent report from reviewer
`round3-source-review` / `IQTfZSd`, followed by a separately labeled parent
reconciliation. Verdict: **qualified semantic pass**, no substantive defect found
in the four admissions; the complete primary and exact imported orbit were
independently inspected. The reviewer freshly compiled dependencies, Claims and
its probe at source revision `84817fda846c96b8cf404920aa6ddae22aba4193`, obtaining
byte-identical Claims/probe logs and8 supports/4 admissions. The review does not
certify the separate graph-proof lane, the eventual integrated revision, current
literature status or universal mathematical proofs.

The sole minor finding is resolved: `Round3SeedAudit.md` now retains the old
2028/32,072,612 delegated count and candidate-hit totals as **superseded and not
independently reproduced**, and supplies immutable accepted-base scope of
**2019 tracked files / 31,892,524 bytes** and reviewed-source scope of
**2028 files / 31,957,468 bytes** including nine additions. The reviewer repeated
full-tree screens and decisive type inspections; the scoped nonduplication
conclusion is unchanged. No reviewed mathematics was modified.

### Final local integrity, cumulative ledger and scope/history gate

The prefinal local integrity, actual cumulative-ledger validation and
scope/history checks all exited0. After the final documentation and manifest
edits, the following **entire gate is rerun**, with actual exit status and summary
in `Round3Finalization.log`; no substantive artifact is edited afterward:

```sh
export PYTHONDONTWRITEBYTECODE=1
D=Proofs/Sorry/Mining/NumberTheory
python3 "$D/Round3ScopeAudit.py" > "$D/Round3ScopeAudit.log" 2>&1 &&
python3 Programs/ConjectureMining/ledger.py --repo . validate --json > "$D/Round3LedgerValidate.log" 2>&1 &&
python3 Programs/ConjectureMining/ledger.py --repo . merge --output /tmp/numbertheory-round3-frontier.json > "$D/Round3LedgerMerge.log" 2>&1 &&
python3 "$D/Round3Validate.py" > "$D/Round3Validate.log" 2>&1
```

The final wrapper also parses the actual merge JSON, asserting schema_version1,
three manifests,43 frontier entries and the exact cumulative cross-team status
counts, and checks the final manifest's array sizes. It prints those derived
summaries to `Round3Finalization.log`. The merge CLI is silent on success;
`Round3LedgerMerge.log` therefore may be empty. The derived scratch JSON is not
the authoritative frontier.

`Round3Validate.py` checks all30 accepted nonmanifest artifact hashes, all five
accepted cumulative array-prefix hashes, the exact new source-delta slices,
95 theorem/axiom records, all26 source admissions and their formalization edges,
no generated oleans, final Lean hashes, probe diagnostics and Python syntax.
Its log identifies the exact final manifest and human-evidence hashes.

`Round3ScopeAudit.py` independently reads the immutable accepted base with
`jj --ignore-working-copy file list/show`, compares **all2280 accepted tracked
files** byte-for-byte to the actual filesystem and verifies that the only changed
accepted file is the cumulative NumberTheory manifest. It also verifies the
baseline hashes against that immutable base and checks that every retained
addition/modification in the read-only jj snapshot summary is inside the owned
subtree. The snapshot check is expressly not a claim about ignored/untracked
caches; no root source/build changes are retained. All accepted Lean modules,
prior audits and the Round2 validator remain unchanged. Final array sizes are
2 seeds,3 papers,53 edges,22 frontier entries and30 checks.

There were no failures in the prefinal gate. Earlier API/probe failures are
retained in the corresponding writer audits, not counted as successful evidence.
The final gate's logs, rather than a manifest entry alone, determine success.

## Durable Round4 frontier — no next round launched

The manifest appends outcome/status records while retaining all prior reasons and
history. `Round3Discovery.md` preserves the bounded OpenAlex reference/citer graph,
canonical locator checks, missing/truncated abstract states, HTTP403 limitation,
and why no further primary was selected. Citation APIs are nonexhaustive leads,
not mathematical evidence.

The best concrete next actions are:

1. Prove CV certificate soundness and finite computability/F₂ bridges against
   the actual orbit, independently of admitted universal termination.
2. Reuse new graph invariants to prove the source CRT/congruence-to-legal-root
   converse and actual bounded enumeration completeness. The structural half of
   the old graph bridge frontier is completed; these remaining halves are not.
3. If pursuing the all-factor/Sylvester bridge, define the actual prime-factor
   set recurrence and prove its conditional product identity; do not drop the
   squarefreeness hypothesis or silently assert greedy density0.
4. If selecting a further paper instead, choose exactly one already evidenced
   unread lead (1607.05267,2601.21901,1511.00601), pin its version and inventory the
   full primary before implementation. These leads remain unread, and the two
   metadata book neighbors are not automatically recommended mining targets.

C2 source clarification remains blocked pending appropriate original-primary
evidence; neither this selected paper nor the new proofs settles it.
