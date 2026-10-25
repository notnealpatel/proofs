# Round 1 independent review and integrated check record

## Verdict and limits

**The coherent batch passes the executed elaboration, axiom-dependency, exact-experiment and independent source-to-Lean fidelity checks.** This is not proof completion: two conjectures are explicitly admitted; the final two source questions and prose research prompts remain documented rather than assigned guessed formal meanings. There is no universal cutoff proof or literature-wide novelty claim.

The printed m-ary classification is preserved as `maryTableClaim`, **alongside its admission-free negation** `not_maryTableClaim`. It has not been replaced by a corrected table. Out-of-order entries remain visible in raw row predicates and are not silently transposed.

## Artifact and source identity

All delivered files are under `Proofs/Sorry/Mining/Enumerative/`:

1. `Research.md` — discovery, scoped repository deduplication, environment, provenance and resulting scope.
2. `PaperInventory.md` — full selected-paper inventory, including historical/answered material and blocked questions.
3. `PartitionClaims.lean` — actual finite partition counts, full literal table propositions, least-cutoff conjecture and support/refutation proofs.
4. `LeanChecks.md` — source-to-definition mapping, API discovery, compiler progression and admission audit.
5. `Experiments.py` — exact executable Sage experiments.
6. `Experiments.md` — conventions, interpreter, independent enumeration checks, complete recorded output and bounds.
7. `manifest.json` — round-1 machine-readable claims, provenance graph, checks and next-round frontier.
8. `Review.md` — this record.

Selected primary source: Arindam Roy, arXiv:2404.03153v4, *Log-concavity And The Multiplicative Properties of Restricted Partition Functions*. The inspected 868-line `paper.tex` has SHA-256 `350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e`. Stable TeX labels and source lines are used instead of unverified rendered conjecture numbers. Inventory coverage applies to these bytes only, not the uninspected later journal version.

The finalized Lean child output was copied by ordinary file operations into the active workspace, as permitted; finalized child workspaces were not modified. The copied Lean file and original audit matched the finalized output byte for byte before appending the separate integration note to the audit. There was no campaign-integration tool available in the supplied tool set. No shared trunk adoption, shared build-file edit or revision-management operation was performed.

## Independent review

A separate read-only reviewer inspected the finalized Lean output at exact child output `5e34d51c34380f536605682c56af7a6e940b6487`, independently read original source lines 440–624 and relevant earlier definitions at lines 49, 57, 65–73 and 200–208, verified the source hash, used `leandoc` exact lookups and focused mathlib inspection, and independently compiled under `autoImplicit=false`.

**Reviewer result: no actionable semantic-fidelity or admission-dependency defects; required corrections: none.** Review output identity: `155cd3f2672dc69035484721e605bbc50dea9b5f`. No files were modified by the reviewer.

| Review obligation | Finding |
|---|---|
| Actual counting objects | `Nat.Partition n` is a multiset of positive parts summing to n, not a partition into n parts. Subtypes impose the allowed parts; existential power witnesses are propositions, not extra colours. Counts are genuine finite cardinalities. |
| Empty object and multiplicity | Repetitions allowed; order ignored; exactly one empty partition. Positivity and zero/one conventions are proved. |
| Square Table 2 | Every printed equality and failure row retained, including complement failures and unreachable constants below the header range. Domain is positive ordered pairs. |
| m-ary Table 4 | Every active row retained; base-3 reversed entries and base-5 rectangle preserved literally. Blank binary failure cell remains blank. Header restrictions exclude, rather than transpose, out-of-order pairs. |
| Full classification | Equality iff the equality table and strict failure iff the failure table. Outside both, natural-number trichotomy implies strict success. No residual clause silently dropped. |
| Cutoff values and quantifiers | Exactly the five displayed k=2..6 rows, with every n>N and leastness over natural cutoffs. Positive center guard prevents a zero-index truncated-subtraction interpretation. |
| False-source preservation | `maryTableClaim` remains the full source proposition; no admitted theorem asserts it. `not_maryTableClaim` genuinely disproves it. |
| Questions 1 and 2 | Exact wording retained in the inventory and audit. Baseline N and eventual/global/finite-exception ambiguity are recorded; no guessed Lean quantifiers or substitute sequence were introduced. |

This is independent review of semantic fidelity and dependency boundaries, not an assertion that the admitted conjectures have been proved. Full-paper inventory was separately completed by the source reader; the independent Lean review scope is the formalized source claims and their relevant definitions.

## Active-workspace Lean check

Executed through a bounded background task, exit **0**:

```sh
set -o pipefail; lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/PartitionClaims.lean \
  2>&1 | tee /tmp/enumerative-round1-integrated-lean.log
```

The only warnings were:

```text
PartitionClaims.lean:209:8: warning: declaration uses `sorry`
PartitionClaims.lean:256:8: warning: declaration uses `sorry`
```

Embedded `#print`/`#check` probes confirmed actual cardinality definitions, the guarded neighbor inequality, least-cutoff predicate, full table propositions and intended theorem signatures. The transitive `#print axioms` output establishes:

| Declaration group | Dependency result |
|---|---|
| `powerPartition_minimalCutoffs` | Contains `sorryAx`; admitted, not proved. |
| `square_table_conjecture` | Contains `sorryAx`; admitted, not proved. |
| `not_maryTableClaim` | Only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. |
| All audited support and semantic-bridge theorems | Dependencies contained in those ordinary foundational axioms; no `sorryAx`. |

There are **exactly two explicit `sorry` proof bodies** and no admissions in definitions. No native execution proof mechanism is used. The refutation depends on count-at-one uniqueness and two distinct actual size-two partitions, `2` and `1+1`; it does not rely on either conjectural admission or a DP/count equivalence assumption. The Lean proof needs a lower bound at size two, not exact evaluation to two.

The independent reviewer reran the same Lean command successfully and obtained the same two warnings and dependency results; their raw log is `/tmp/partition-independent-review-axioms.log`. Commands, warnings and consequential dependency outcomes are retained here so the audit does not rest solely on temporary logs.

## Active-workspace exact Sage check

Executed through a bounded background task, exit **0**:

```sh
set -o pipefail; SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
  /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/Experiments.py \
  2>&1 | tee /tmp/enumerative-round1-integrated-sage.log
```

Interpreter identity matched `/opt/sage-10.9/bin/python`; Sage version was **10.9**. Integrated elapsed time was **0.253168 seconds**. The recorded original run in `Experiments.md` took 0.246533 seconds; all mathematical outputs agree.

- DP versus actual Sage `Partitions(n, parts_in=allowed)` object iteration: **217 comparisons, zero mismatches**, seven families, every n=0..30.
- Square Table 2: **31,375** pairs with `1<=m<=n<=250`, **zero classification mismatches**; 33 equalities, 741 failures, 30,601 strict successes.
- Literal m-ary Table 4: smallest counterexample `(m,alpha,beta)=(2,1,1)`; exact counts `1,1,2`, difference **-1**. There are 125 omitted binary failures in the tested triangle. Ordered-heading and explicitly proposed symmetry-repair interpretations are analyzed separately, not conflated.
- Base-3 reversed rows produce two heading-domain omissions. Base-5 rectangle includes false equalities; these are separately tabulated in `Experiments.md`.
- k=2: centers 1..2041; last observed failure **1041**, difference **-5695922185615**; no failures at centers 1042..2041.
- k=3: centers 1..16655; last observed failure **15655**, difference **-434145527131309396**; no failures at centers 15656..16655.
- The large proposed k=4,5,6 cutoffs were **not tested**.

The negative differences at the proposed cutoffs rule out smaller cutoffs, given the tested count interpretation. The following 1,000 passing centers do **not** establish that the tail remains log-concave forever. DP agrees with actual finite enumeration on the stated small window; no universal recurrence-to-Lean-count theorem is asserted.

## Inventory/status interpretation

Current source inventory: **3 active conjectures, 2 active questions, 1 explicit prose cutoff problem, 2 informal research directions**. Of the three conjectures, two are faithfully formalized with admissions and one is formally refuted. The two questions and three prose directions are blocked or underspecified as recorded, not silently omitted. Historical conjectures and answered rhetorical questions are separately retained in the inventory and manifest; their manifest `blocked` status means not transcribed here, **not** mathematically unresolved.

The prose cutoff problem partly overlaps C2; that overlap is explicit and is not counted as another discovery. The paper's earlier abundance problems are reported as answered by its theorems, not promoted to current open claims. Bibliographic titles and commented TeX candidates are not invented conjectures. The existing m-ary object family is acknowledged as repository overlap, not a second novel OEIS seed.

## Durable next actions

`manifest.json` contains precise claim IDs and a frontier covering: effective infinite-tail bounds, full square-table proof, later-source/corrigendum inspection without overwriting the false original, clarified readings of Q1/Q2, fractional-series sign conventions, imported multiset hypotheses, the unselected Dong–Ji lead and bounded citation-coverage limitations. The fixed manifest is a round-1 ledger; future rounds should retain these claims and statuses rather than replace prior evidence.

## Historical limited local assertions (not accepted schema validation)

The local assertion script below did not reject unknown paper fields and therefore did not establish conformance to the accepted schema. Its historical output is retained transparently; the accepted integrated validator correction is recorded at the end of this file.

Executed `python /tmp/enumerative-round1-validate.py` through a bounded background task, exit **0**. Output:

```text
PASS: 8 expected artifacts; manifest schema/cross-links; 13 claim records (8 current, 5 historical/answered).
PASS: 18 theorem declarations; all axiom reports present; 16 admission-free, exactly 2 admitted.
PASS: final Lean file matches reviewed child; original primary-source SHA256 matches.
```

Final Lean SHA-256: `6fc4c5dd26a5adad4cdca65fbcfa225b0100de8cd9a8bfba6a5d2ca4c89ff48f`. Experiment script SHA-256: `1f362c993d00db8a464926b47de14420dc7a5b614108e6fab53dd2d58c0a6677`.

Validation script retained below; the copied-child and raw-log paths are session-local evidence paths, while the checks and expected identities are durable here:

```python
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

root = Path('Proofs/Sorry/Mining/Enumerative')
expected_files = {'Research.md', 'PaperInventory.md', 'PartitionClaims.lean',
                  'LeanChecks.md', 'Experiments.py', 'Experiments.md',
                  'manifest.json', 'Review.md'}
assert {p.name for p in root.iterdir()} == expected_files
manifest = json.loads((root / 'manifest.json').read_text())
assert manifest['round'] == 1 and manifest['team'] == 'enumerative'
assert set(manifest) == {'round', 'team', 'seeds', 'papers', 'edges', 'frontier', 'checks'}
assert len(manifest['seeds']) == 1 and manifest['seeds'][0]['oeis_id'] == 'A346160'
assert len(manifest['papers']) == 1 and manifest['papers'][0]['inventory_complete'] is True
claims = manifest['papers'][0]['claims']
assert len(claims) == 13 and len({c['id'] for c in claims}) == 13
required = {'id', 'location', 'kind', 'statement', 'status', 'lean_file', 'lean_declaration', 'notes'}
statuses = {'formalized_sorry', 'proved', 'refuted', 'blocked', 'duplicate'}
code = (root / 'PartitionClaims.lean').read_text()
theorems = set(re.findall(r'(?m)^theorem (\w+)', code))
assert len(theorems) == 18
for claim in claims:
    assert required <= set(claim)
    assert claim['kind'] in {'conjecture', 'question', 'problem'}
    assert claim['status'] in statuses
    if claim['lean_file'] is not None:
        assert Path(claim['lean_file']).is_file()
        assert claim['lean_declaration'].split('.')[-1] in theorems
    else:
        assert claim['lean_declaration'] is None
assert Counter(c['status'] for c in claims) == {
    'formalized_sorry': 2, 'refuted': 1, 'blocked': 10}
assert len(re.findall(r'(?m)^  sorry$', code)) == 2
log = Path('/tmp/enumerative-round1-integrated-lean.log').read_text()
audit = {name.split('.')[-1]: axioms for name, axioms in
         re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)}
assert set(audit) == theorems
admitted = {name for name, axioms in audit.items() if 'sorryAx' in axioms}
assert admitted == {'powerPartition_minimalCutoffs', 'square_table_conjecture'}
assert 'sorryAx' not in audit['not_maryTableClaim']
for name, axioms in audit.items():
    assert set(re.findall(r'\w+(?:\.\w+)*', axioms)) <= {
        'propext', 'Classical.choice', 'Quot.sound', 'sorryAx'}
assert code == Path('/home/exedev/.yah/jj/01a17150-ed55-71aa-ab8a-e84987b5d2e7/workspaces/dispatch-OheVEEO/Proofs/Sorry/Mining/Enumerative/PartitionClaims.lean').read_text()
source = Path('/tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-2404-03153/paper.tex').read_bytes()
assert hashlib.sha256(source).hexdigest() == '350b291c53d0ecb0b1ca5b8590b9fab50d6001578ca44718a8a78bf450ea6a8e'
for edge in manifest['edges']:
    assert edge['relation'] in {'seed_paper', 'cites', 'cited_by', 'shared_object', 'formalizes'}
    assert len(edge['nodes']) >= 2 and edge['evidence']
for frontier in manifest['frontier']:
    assert {'id', 'reason', 'next_action'} <= set(frontier)
print('PASS: 8 expected artifacts; manifest schema/cross-links; 13 claim records (8 current, 5 historical/answered).')
print('PASS: 18 theorem declarations; all axiom reports present; 16 admission-free, exactly 2 admitted.')
print('PASS: final Lean file matches reviewed child; original primary-source SHA256 matches.')
```

## Accepted integrated ledger validation — schema correction

The accepted ledger implementation is absent from this assigned baseline. It was invoked by absolute path, read-only, from the adopted ledger workspace, explicitly targeting this active workspace. The validator SHA-256 is `0fa19afb47128e622f299e392f99e545fb0a03b139b8cada31df1515cd9347c6`. No files outside this subtree were changed.

Before correction, the actual validator exited **1** with exactly one error: `$.papers[0].source_evidence unknown field`. That field was removed; its complete text is preserved in Research.md. All other manifest object fields were inspected against the accepted constants, and the actual validator checks all nested fields and declaration references. The previous local assertions were incomplete schema checks and are now labeled accordingly.

After correction, this exact command ran through a bounded background task and exited **0**:

```sh
python /home/exedev/.yah/jj/01a17150-ed55-71aa-ab8a-e84987b5d2e7/workspaces/integration-tkzlJIv/Programs/ConjectureMining/ledger.py --repo /home/exedev/.yah/jj/01a17150-ed55-71aa-ab8a-e84987b5d2e7/workspaces/dispatch-LysBelJ validate --json
```

Actual output:

```json
{
  "diagnostics": [
    {
      "code": "absent",
      "field": "$",
      "manifest": "Proofs/Sorry/Mining/Graphs/manifest.json",
      "message": "manifest is not present",
      "severity": "info"
    },
    {
      "code": "absent",
      "field": "$",
      "manifest": "Proofs/Sorry/Mining/NumberTheory/manifest.json",
      "message": "manifest is not present",
      "severity": "info"
    }
  ],
  "manifest_count": 1,
  "status_counts": {
    "blocked": 10,
    "duplicate": 0,
    "formalized_sorry": 2,
    "proved": 0,
    "refuted": 1
  }
}
```

There are no schema errors or warnings; the two absence notices are informational and concern other teams not present in this baseline. Only manifest/research/review documentation changed. Lean SHA-256 remains `6fc4c5dd26a5adad4cdca65fbcfa225b0100de8cd9a8bfba6a5d2ca4c89ff48f`, matching the previously compiled/reviewed file; Lean was therefore not rerun.
