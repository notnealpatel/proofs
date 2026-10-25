# A211480 recurrence coverage correction (ROUND6 bookkeeping only)

## Scope and source-to-definition audit

This is **not a new mining round** and contains no new source selection,
experimentation or proof attempt. It corrects an omission in accepted ROUND5:
`A211480-Barker-recurrence` was fully precise but left `blocked` solely because
its universal formal statement/proof had not been written. Admissions are
permitted, so lack of proof is not an encoding blocker.

The original pinned primary is unchanged: OEIS A211480 internal revision #44,
June 10 2023 08:09:08; retained `A211480Canonical.html`, SHA256
`72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f`.
The actual HTML line 148, between Barker's `%F` “Conjectures” Start/End
markers, reads (HTML entities decoded):

```text
a(n) = 2*a(n-1) - a(n-2) + a(n-3) - 2*a(n-4) + a(n-5) for n>=5.
```

This is the same literal statement retained in `A211480Inventory.md` §3 C3.
The corrected `%O 0,2` and source `%N` signed ordered-triple count are retained.
`A211480Recurrence.lean` imports and reuses the accepted
`Mining.Enumerative.A211480.signedTripleCount`: the cardinality of the actual
finite inclusive integer-box class `[-n,n]^3` with `w+2*x+3*y=1`. It does not
define a recurrence sequence, introduce an arbitrary sequence, or rely on the
partition conjecture as a hypothesis.

The sole new theorem is `Mining.Enumerative.A211480.barker_recurrence`:

* parameter `n : Nat`, hypothesis `5 ≤ n` (inclusive);
* each sequence argument is the natural index `n`, `n-1`, ..., `n-5`;
  the hypothesis makes every referenced index legal, including zero at five;
* every cardinality is cast to `Int` **before** arithmetic, so the minus signs
  are genuine integer subtraction, not truncated natural differences;
* literal coefficient vector `2,-1,+1,-2,+1`, in source order;
* proof body is explicitly `sorry`. **The recurrence is not proved.**

The adjacent false shifted generating function remains refuted; neither it nor
Etienne's formulas was silently repaired. The existing bounded recurrence
check `5..100` remains finite evidence only; no experiment was rerun here.

## Exact changes and preservation

* Add `A211480Recurrence.lean`: one precise admitted theorem, no proof attempt.
* Add `Round6Checks.lean`: imports the old aggregate and new module; actual
  `#check`, `#print` and transitive `#print axioms` for the new declaration.
* Manifest round changes 5 → 6 **only as coverage-fix bookkeeping**; schema and
  root configuration are unchanged. One existing record changes `blocked` →
  `formalized_sorry`, receives the exact Lean file/name, and appends a marked
  correction to its old notes. Statement, location and all original notes
  remain. Add one `formalizes` edge and one check record; append a marked
  completion suffix to the existing recurrence frontier. Proof work remains
  actionable, but the statement-encoding omission is closed.
* Add `Round6Baseline.json`: the complete old round5 manifest and SHA256 hashes
  of **all 60** accepted nonmanifest files. All 60 remain byte-identical,
  including old mathematical modules, inventory, `Round5Validate.py`, audit,
  build, ledger and validation evidence. Old references to “sole admission”
  and old counts are explicitly historical snapshots, not current totals.
* Add `Round6Validate.py`, this review, independent review record, and actual
  follow-up gate logs. The new supplement checks the exact allowed manifest
  delta against the snapshot; it does not rewrite or weaken the frozen old
  validator's assumptions. Do not run the old validator against the extended
  current manifest/glob and mistake that for its original round5 snapshot.

Local source-record counts remain **55**, across the same five primary-source
containers (four scholarly papers and the OEIS entry, not a new paper):

| Status | accepted ROUND5 | coverage fix |
|---|---:|---:|
| formalized_sorry | 22 | 23 |
| blocked | 16 | 15 |
| duplicate | 14 | 14 |
| refuted | 3 | 3 |

There are **zero new source claims and zero completed source proofs**.
The A211480 mathematical batch now has **37 public declarations**, comprising
**28 theorems/lemmas (26 admission-free, 2 direct admissions, no additional
admitted dependent results)** and **9 definitions**. The only `sorryAx`
dependencies are the old `partition_conjecture` and new `barker_recurrence`.
All other public dependencies are contained in
`{propext, Classical.choice, Quot.sound}`. No new definition was needed.

## API discovery and actual compilation

`leandoc` is installed. `leandoc --help` returned identifier miss, not usage;
this is not unavailability. Exact lookup for existing `signedTripleCount`
missed (local declarations are not necessarily indexed). A concept query
`integer cast natural number` produced an overbroad 10,626-hit search object,
not useful focused evidence; exact `leandoc Int.ofNat` returned an exact match
with absent generated signature. The actual new aggregate compiler probe
settled `Int.ofNat : Nat → Int` and printed the full elaborated theorem with
all count casts and the `5 ≤ n` hypothesis. No guessed API was needed.

Actual commands executed, all exit zero:

```sh
env -u LEAN_PATH lake build \
  +Sorry.Mining.Enumerative.A211480Claims \
  +Sorry.Mining.Enumerative.A211480Checks \
  +Sorry.Mining.Enumerative.A211480Lattice \
  +Sorry.Mining.Enumerative.A211480Support \
  +Sorry.Mining.Enumerative.A211480Signed \
  +Sorry.Mining.Enumerative.Round5Checks \
  +Sorry.Mining.Enumerative.A211480Recurrence \
  +Sorry.Mining.Enumerative.Round6Checks

env -u LEAN_PATH lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/A211480Recurrence.lean
env -u LEAN_PATH lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/Round6Checks.lean
env -u LEAN_PATH lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/Round5Checks.lean
```

Retained evidence: `Round6Build.log` ends
`Build completed successfully (8702 jobs)` and contains exactly the two
intended admission warnings from old Claims and new Recurrence. The direct
new-module `Round6RecurrenceCheck.log` has exactly its one intended admission
warning. `Round6AxiomAudit.log` prints the new theorem, explicit sorry body and
transitive axiom dependency. Imported command output is not automatically
replayed by Lean: therefore the old aggregate was **actually rerun**, with its
36 reports retained in `Round6PriorAxiomAudit.log`. Together these two fresh
audit logs cover all 37 current public declarations exactly once. There were
no compiler errors or unexpected warnings.

## Independent review

Exactly one read-only child (`r6-source-review`), with no descendants, compares
the exact primary HTML, actual count definition, inventory, new module/check
and final manifest. Input is a content-and-SHA256 bundle, not a paraphrase.
Its final verdict, evidence limits and exact reviewed identities are retained
in `Round6IndependentReview.md`. The supplement requires the current module,
check and manifest hashes to match that independently reviewed bundle.
Source fidelity, elaboration and proof completion remain distinct.

## Ledger and final gates

After the **final manifest edit**, execute the actual repository tools:

```sh
python3 Programs/ConjectureMining/ledger.py --repo . validate --json \
  > Proofs/Sorry/Mining/Enumerative/Round6LedgerValidate.json
python3 Programs/ConjectureMining/ledger.py --repo . merge \
  --output /tmp/a211480-r6-merged-final.json \
  > Proofs/Sorry/Mining/Enumerative/Round6LedgerMerge.log 2>&1
python3 Proofs/Sorry/Mining/Enumerative/Round6Validate.py \
  --merged /tmp/a211480-r6-merged-final.json \
  > Proofs/Sorry/Mining/Enumerative/Round6Validation.log
```

The actual ledger validation returned `diagnostics: []` across three repository
manifests; actual merge succeeded, with 158 graph nodes and 168 edges at this
workspace state. Those global graph counts include other teams, not extra
local claims. The supplement checks exact retention of all 55 current local
claim occurrences in that merged graph, all 60 frozen old artifacts, the
single permitted record correction plus append-only history, exact local
counts, pinned source literal, complete transitive audits, actual build/direct
check output and independent reviewed hashes. No source-local `.olean`,
`.ilean` or `__pycache__` is introduced. Final supplement output is retained
in `Round6Validation.log`; all gates must pass before handoff.

No root configuration changes, revision/adoption operations, new discovery,
new proof work or broad refactoring were performed. The remaining frontier is
proof of this already-encoded recurrence (and the separately admitted Beck
conjecture), not another attempt to rediscover or restate the same source.

## Observed final closure (executed, not deferred)

The actual remaining `Round6Validate.py --merged
/tmp/a211480-r6-merged-final.json` gate was executed and **passed, exit 0**.
No assertion failed and no mathematical or manifest correction was required.
The sole subsequent validator improvement adds optional `--ledger-log PATH`
(defaulting to the retained local log), allowing the parent to supply a fresh
integration ledger report. `--merged PATH` already accepts external parent
merge output. The validator asserts only the **local 55 claim/status counts**
and their exact merged occurrences; it deliberately asserts no repository-wide
status totals, node totals or edge totals. Concurrent Graphs integration may
change those global totals without causing a stale-count failure.

After that validator-only edit, the actual repository ledger validation,
actual merge, and final supplement were **all rerun and passed, exit 0**:

```sh
python3 Programs/ConjectureMining/ledger.py --repo . validate --json \
  > Proofs/Sorry/Mining/Enumerative/Round6LedgerValidate.json
python3 Programs/ConjectureMining/ledger.py --repo . merge \
  --output /tmp/a211480-r6-merged-final.json \
  > Proofs/Sorry/Mining/Enumerative/Round6LedgerMerge.log 2>&1
python3 Proofs/Sorry/Mining/Enumerative/Round6Validate.py \
  --ledger-log Proofs/Sorry/Mining/Enumerative/Round6LedgerValidate.json \
  --merged /tmp/a211480-r6-merged-final.json \
  > Proofs/Sorry/Mining/Enumerative/Round6Validation.log 2>&1
```

Observed final ledger diagnostics are empty; merge output has 158 nodes and
168 edges (informational global snapshot only). The supplement printed all six
success lines: 60 frozen files byte-identical; exact narrow manifest delta and
55 local claims; pinned source and unchanged independently reviewed hashes;
full 37-declaration audit with 28 theorems/lemmas, 26 admission-free, two direct
admissions and nine definitions; canonical build/direct check/actual ledger
retention; coverage-only limitation. Final module/check/manifest hashes remain
those in `Round6IndependentReview.md`; no refresh or new review is needed.
No manifest edits occurred after the successful final ledger/merge run.
**The coverage-fix batch is closed; both universal conjectures remain admitted.**
