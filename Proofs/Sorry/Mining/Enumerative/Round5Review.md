# ROUND5 closure: OEIS A211480

## Result and scope

This bounded continuation closes the accepted `R5-OEIS-A211480` frontier. It
adds a fully inventoried **OEIS entry, not a fifth scholarly paper**. The
canonical primary is A211480 internal revision **44, June 10 2023 08:09:08**,
retained as `A211480Canonical.html` (12,675 bytes, 261 lines), SHA-256
`72d32c18a8ab2af371841ada195f46f61648ca098643e9a257938e389c04e11f`.
The entire source was inspected; this is not exhaustive literature coverage.
`Round5Research.md` retains the bounded discovery/dedup route and limitations.
No new discovery round or trunk adoption is performed.

**The main structural conjecture remains `formalized_sorry`, not proved.**
Its exact statement equates, for every `n : ℕ` including zero:

* the number of **ordered** integer triples `(w,x,y)` in the inclusive box
  `[-n,n]^3` with `w + 2*x + 3*y = 1`;
* the number of actual unordered positive `Nat.Partition (4*n+2)` objects
  whose multiset has **exactly three** parts.

It is not a recurrence-defined sequence, arbitrary sequence parameter,
composition count, or partitions-into-at-most-three interpretation. Printed
formula refutations are kept separate from this still-unproved equality.

## Complete primary-source inventory

| Local claim | Literal source location | Final status |
|---|---|---|
| Beck partitions | HTML 136–137, `%C` | `formalized_sorry`; agreement on `n=0..100`, no universal proof |
| Barker GF | HTML 142–151, GF at 145 | `refuted`: coefficient at degree 1 is 0, actual count is 3; exact Sage witness, not a Lean FPS theorem |
| Barker recurrence | HTML 148, inclusive `n≥5` | `blocked`: faithfully recorded, verified only at `5..100`; no universal formal statement yet |
| Etienne joined formula | HTML 154 | `refuted`: both printed expressions give 0 at one versus actual 3; final-floor clause independently refuted in Lean |

The inventory preserves **both** Etienne expressions, every floor, the parity
exponent, the signed recurrence coefficients and legal starting index. The
current offset is `%O 0,2` (HTML 202), corrected June 9 2023 (HTML 208). The
stale formulas are not silently repaired. The plus-sign floor comparison is a
reader-derived route, not a quotation of the source. The Hurt statistic and
later Etienne interleaving comment are retained as unverified nonconjectural
context; no question was manufactured from them. See `A211480Inventory.md`.

## Integrated Lean artifacts and actual paid obligations

All files are local to `Proofs/Sorry/Mining/Enumerative/`.

* `A211480Claims.lean`: transparent actual finite objects; source equality
  (sole new `sorry`); kernel-checked signed counts zero/one; independent
  counterexample to the literal integer-floor formula.
* `A211480Checks.lean`: explicit radius-one solution set; genuine emptiness of
  three positive parts totaling two; source equality at zero, independent of
  the universal admitted theorem.
* `A211480Lattice.lean`: actual nonnegative weighted triples, equivalent
  unrestricted membership; slice and tail bijections; six-step count recurrence;
  six seeds; full residue formula for every quotient and residue below six.
* `A211480Support.lean`: actual-partition multiplicity bijection, with positive
  multiplicity of three guarding subtraction. Reuses accepted partition
  conjugation rather than duplicating the object. Proves
  `threePartCount n = coinCount (4*n-1)` under the explicit `1≤n` hypothesis.
* `A211480Signed.lean`: both bad-region cardinalities and their disjointness.
  Its predecessor-dependent second identity explicitly requires `1≤n`.
* `Round5Checks.lean`: aggregate import/signature/full transitive axiom audit;
  adds no mathematical proof or admission.

The support writer's original temporary-contract checks are preserved in
`A211480SupportChecks.md`, with an appended actual-integration closure. They
are **not** the evidence substituted for real dependency compilation.
`A211480LatticeChecks.md` retains focused leandoc discovery and compiler probes.

### Actual normal build and axiom checks

Commands (all executed with normal Lake, no source-local olean workaround):

```sh
env -u LEAN_PATH lake build \
  +Sorry.Mining.Enumerative.A211480Claims \
  +Sorry.Mining.Enumerative.A211480Checks \
  +Sorry.Mining.Enumerative.A211480Lattice \
  +Sorry.Mining.Enumerative.A211480Support \
  +Sorry.Mining.Enumerative.A211480Signed \
  +Sorry.Mining.Enumerative.Round5Checks

env -u LEAN_PATH lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/A211480Claims.lean
env -u LEAN_PATH lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/Round5Checks.lean
```

**Observed:** all exit zero; `Round5Build.log` ends
`Build completed successfully (8700 jobs)`. An earlier actual five-module
build also rebuilt Support and Signed against the integrated Lattice module.
`Round5ClaimsCheck.log` contains exactly the intended main admission warning.
`Round5AxiomAudit.log` contains one report per **36 public declarations**:
**27 theorems/lemmas, of which 26 are admission-free, plus 9 definitions**.
Only `Mining.Enumerative.A211480.partition_conjecture` depends on `sorryAx`.
Every other public declaration has dependencies contained in
`{propext, Classical.choice, Quot.sound}`; private helper dependencies are
included transitively. There is no native-code-evaluation proof dependency.
Importing the main admission does not contaminate the proved support results.

Concrete compilation failures encountered and repaired without semantic
weakening: the zero-case helper used guessed `eq_empty_iff_forall_not_mem`,
corrected to documented `Finset.eq_empty_iff_forall_notMem`; the aggregate's
initial declaration-doc comment before imports was rejected, corrected to an
ordinary block comment. The rejected aggregate run was followed by the full
successful six-target run and separate direct compiler checks. Lattice API
product/filter feedback is recorded in its own check report.

## Exact executable experiments

The retained parent run is `Round5Experiments.log`:

```sh
/usr/bin/time -f '\nexternal_elapsed_seconds=%e\nmax_rss_kib=%M\nexit_status=%x' \
  /opt/sage-10.9/bin/python \
  Proofs/Sorry/Mining/Enumerative/A211480Experiments.py
```

**Observed:** Sage 10.9, Python 3.14.7, exit zero, external 2.67 seconds,
maximum RSS 221,816 KiB. The exact final mathematical marker is
`PASS_WITH_LITERAL_SOURCE_COUNTEREXAMPLES`, followed by the time diagnostics.
The script uses integers/rationals and explicit formal-series precision 103;
no floating inference is used. It independently enumerates signed solutions
and nondecreasing positive partition triples. It checks:

* all source equality cases `n=0..100`, including complete hand-sized zero and
  one object sets: no mismatch;
* all 47 canonical printed terms `a(0)..a(46)`: no mismatch;
* corrected comparison floor: agreement only within that finite window;
* Barker recurrence at every legal tested `n=5..100`: no failure;
* printed GF and **each** Etienne expression separately: first mismatch
  `(n, expression, actual) = (1,0,3)`; their one-place shifts are separately
  diagnosed only over the tested ranges.

`A211480Experiments.md` retains explicit sagedoc environment/API discovery,
constructor conventions and full experiment design. None of these finite
checks proves universal equality, recurrence, or expression equivalence.

## Independent exact-file review

Reviewer `r5-final-review` performed read-only comparison of the **complete
primary HTML**, all five mathematical Lean modules, aggregate module,
inventory, experiment code/report, design, research and new manifest records.
Final verdict: **“no actionable semantic defects found”**. The reviewer
explicitly identified the unpaid main admission and separated the formula
refutations. They read the final successful build and full axiom logs; they
**did not independently rerun Lean**. They **did independently rerun the
retained script** using the stated Sage executable: exit zero, same marker,
internal elapsed 0.193412 seconds, same bounds/witnesses.

These are the source-code identities independently reviewed and then
rechecked by the parent after integration:

| Artifact | SHA-256 |
|---|---|
| Claims.lean | `28cdc7995a876c77dfaeb62eb7f3ef3c5dafc101521ed615c250f2f97bec5470` |
| Checks.lean | `62de140dfdda2c4764312f142c526f8fc82b3aba5fa738ea7f14e1693f973964` |
| Lattice.lean | `8c92d7dd15035c520144cd2eb5e6ef9ff504fd540cf0a126b66feae3280c82b4` |
| Support.lean | `96c28c293388bdbc04e8b29cb270455cce3911c625ce6f546c60763de1200a79` |
| Signed.lean | `88cbe53fa41ffdca9fd6d3224ccb959f6f88077fa6f765c9c754491cb1666ad2` |
| Round5Checks.lean | `2aefb18988181fb94bdbdc1cfd785c8816fe5f00cf69cd7a38f9f17263956d6f` |
| Experiments.py | `9b302716065514155f2d04db8f5a8ada9f1d28ec4b69f22628c79a544bc776e4` |

Subsequent reconciliation changes only administration/docs/validator, not these
mathematical artifacts. Semantic review is separate from the following gates.

## Ledger, merge, and preservation closure

The final manifest retains all 51 accepted claim records and adds four, for
55 local source claims across four old paper containers plus one explicitly
nonpaper OEIS container. Local statuses are 22 `formalized_sorry`, 16 `blocked`,
14 `duplicate`, 3 `refuted`. Support theorems are not falsely counted as solved
source claims. Old 37 nonmanifest artifacts and old snapshot validators remain
byte-identical. Accepted seed/paper/edge/check/frontier prefixes are preserved;
the old A211480 action receives only a marked continuation suffix. The new
frontier records precisely reuse proved supports rather than resetting work.

Executed closure commands, repeated after final reconciliation edits:

```sh
python3 Programs/ConjectureMining/ledger.py --repo . validate --json \
  > Proofs/Sorry/Mining/Enumerative/Round5LedgerValidate.json
python3 Programs/ConjectureMining/ledger.py --repo . merge \
  --output /tmp/r5-merged-final.json
python3 Proofs/Sorry/Mining/Enumerative/Round5Validate.py \
  --lean-log Proofs/Sorry/Mining/Enumerative/Round5ClaimsCheck.log \
  --lean-log Proofs/Sorry/Mining/Enumerative/Round5AxiomAudit.log \
  --lake-log Proofs/Sorry/Mining/Enumerative/Round5Build.log \
  --experiment-log Proofs/Sorry/Mining/Enumerative/Round5Experiments.log \
  --ledger-log Proofs/Sorry/Mining/Enumerative/Round5LedgerValidate.json \
  --merged /tmp/r5-merged-final.json \
  > Proofs/Sorry/Mining/Enumerative/Round5Validation.log
```

**Observed closure:** schema diagnostics empty across three repository
manifests; merge succeeds (146 nodes, 152 edges), and the supplement passes.
The supplement consumes the actual outputs; it checks exact retention of all
55 local claim occurrences in the merged graph, source hash/size, complete
36-declaration audits including attributed theorems and lemmas, only the one
allowed direct admission and no admitted dependent supports, actual experiment
marker/witnesses, and no source-local `.olean`, `.ilean` or `__pycache__`.
It does not replace Lean, source fidelity review, or mathematical proof.
The final gate logs are retained alongside this document; a 296,560-byte
repository-wide merged graph is emitted to `/tmp` rather than duplicated into
this local batch. A provisional closure run also passed before this final
write; final gate commands are rerun after it.

## Durable frontier: exact unpaid work

`A211480ProofRoute.md` is an informal universal proof design, **not** checked
proof. For `n≥1`, still formalize coordinatewise addition/subtraction of `n`
between the signed box and bounded weight-`6*n+1` nonnegative triples, then
prove the exhaustive good/bad decomposition (third coordinate automatically
bounded). Combine already-proved bad-region counts/disjointness to obtain

```text
coinCount(6*n+1) = signedTripleCount n + coinCount(4*n) + coinCount(2*n-1).
```

Use the already-proved full residue formula and actual partition bridge for
the three `n mod 3` arithmetic cases and cancellation, then reuse the proved
zero case. Only after compiling that real bridge and auditing the resulting
universal theorem may the source status change from `formalized_sorry`.
The separate source recurrence remains a future formalization action; neither
source-line repair nor more bounded agreement pays that universal obligation.
