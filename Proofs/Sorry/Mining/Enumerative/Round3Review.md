# Enumerative ROUND3 integration and review

## Completed scope and mathematical status

This is the bounded continuation of accepted **R3-DJ-kregular-unified**. One
new primary version was selected: Craig–Pun **arXiv:1911.05264v4**, 20 August
2021, DOI10.1007/s40993-020-00228-8. The full TeX and all eight PDF pages,
including twelve references, were inspected. The TeX has 50773bytes,
988 LF separators and 989 logical lines (no terminal newline), SHA256
`917d2a8fcfc85ecdd7080a0b6837c718142eca3615cd537347f8f88815cab379`.
Publisher full text was unavailable; its preview is not complete journal
coverage. `Round3Research.md` preserves the selection edge, bibliography and
bounded incoming-citation leads, OEIS negative attempt, semantic dedup scope,
retrieval limitations and version discrepancies.

The integrated artifacts are `CraigPunClaims.lean`, `CraigPunInventory.md`,
`CraigPunLeanChecks.md`, `CraigPunExperiments.py`, `CraigPunExperiments.md`,
`Round3Checks.lean`, `Round3Validate.py`, this report, `Round3Research.md` and
the cumulative exact-schema `manifest.json`, exclusively in this directory.
All fifteen accepted nonmanifest artifacts remain byte-identical. No finalized
child workspace was mutated. No additional source round or root configuration
change was undertaken.

The count is an actual finite subtype of `Nat.Partition n`, allowing exactly
parts not divisible by k, with repeated allowed parts and the unique empty
partition. Accepted `DongJiClaims.q` is reused for distinct partitions, not
identified with the nonidentical odd-part object class. Admission-free support
includes count/cardinality agreement, zero and positivity, equality with the
ordinary count below k, exact binomial Jensen coefficients and a positive top
coefficient. The source's all-real-root definition allows repeated roots;
zero polynomial is excluded by the actual predicate and intended counts never
produce one. Signed cubic differences are over integers, not truncated Nat
subtraction. Inclusive Jensen shifts and positive centers differ by one.

All twelve conjectural minimum-table cells retain global tails AND leastness
over all natural cutoffs. Actual minima use Nat.find only after explicitly
admitted infinite-tail existence, not a finite experiment. Fixed-degree
stability in k, fixed-k bounded ratio as degree tends to infinity and the
separately qualified “possibly converges” candidate retain their quantifier
order and modality. Ordinary cutoffs are normalized to the same least-natural
Jensen-shift convention, not introductory sufficient cutoffs. Real division
is transparently totalized at zero; eventual denominator positivity remains
an unproved support obligation, not an assumed theorem. No ratio→1, uniform
all-k bound or invented interpretation of “grow like” is asserted.

**No universal conjecture proof is claimed.** The new module has26 theorems:
10 admission-free support results,12 explicit admissions and4 checked helpers
with transitive admitted dependencies. Across all three modules there are52
theorems: **31 independent of sorryAx,17 explicit admissions and4 additional
sorryAx-dependent helpers**. The new ordinary/regular minimum and ratio
definitions also transitively depend on admissions. The accepted binary-table
refutation remains independent. Three historical source conjectures are
resolved/reported resolved in the literature; encoding them does not make them
new open problems or supply their Lean proofs.

## Recovery, deduplication and exact-schema preservation

The cumulative local manifest has3papers and45source-local records:
**19 formalized_sorry,16 blocked,9 duplicate,1 refuted,0 proved**. These are
ledger coverage counts, NOT independent novel conjecture or theorem counts.
The selected paper contributes22records, including all twelve separate table
cells, three historical items, main eventuality, three precise/qualified prose
suggestions, two vague prompts and an explicitly out-of-scope RH background
inventory boundary. Six degree2/3 cells for k=3,4,5 and three historical items
are marked duplicate/subsumed with their precise relationship, not discarded.

Old23IDs/statements/locations/kinds are preserved. Only four old claim records
transition from blocked to formalized_sorry; exact original note prefixes are
retained with an explicit ROUND3 recovery suffix:

| Original ID | Matching new declaration / recovery |
|---|---|
| DJ-H1-Chen-p-cubic | chen_cubic_historical, weak center n≥95 |
| DJ-H2-ChenJiaWang-p-order-d | recovered_dongJi_order_d, actual n−1 shift, checked positive N+1 witness |
| DJ-H3-CraigPun-cp1 | recovered_dongJi_cp1, BOTH distinct q tails from33/121 |
| DJ-H4-CraigPun-kregular-minima | recovered_dongJi_all_minima, ALL three LC and three cubic center-minimum clauses |

The two parent-added recovery helpers add no new sorry body and explicitly
print their transitive sorryAx dependencies. The general methodological
Dong–Ji prompt remains blocked. Original papers, seed,13edges,14frontier
records and12checks are cryptographically checked after reversing ONLY those
four documented recovery transitions and appended frontier-action suffixes.
No unused OEIS identifier was promoted to a seed without conjectural content.

## Actual integrated commands and outcomes

All compiler and experiment calls used bounded background tasks; their complete
outputs were inspected. Commands run from the assigned repository workspace:

```sh
set -o pipefail
lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/PartitionClaims.lean \
  2>&1 | tee /tmp/enumerative-round3-partition-lean.log
lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/DongJiClaims.olean \
  Proofs/Sorry/Mining/Enumerative/DongJiClaims.lean \
  2>&1 | tee /tmp/enumerative-round3-dongji-lean.log
LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false \
  -o Proofs/Sorry/Mining/Enumerative/CraigPunClaims.olean \
  Proofs/Sorry/Mining/Enumerative/CraigPunClaims.lean \
  2>&1 | tee /tmp/enumerative-round3-craigpun-lean.log
LEAN_PATH="$PWD/Proofs${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean -DautoImplicit=false \
  Proofs/Sorry/Mining/Enumerative/Round3Checks.lean \
  2>&1 | tee /tmp/enumerative-round3-semantic-lean.log
```

**All exit0.** Exactly2+3+12=17expected sorry warnings; no other warnings or
errors. Each declared theorem is audited by actual `#print axioms`, plus seven
new load-bearing definitions. Only propext/Classical.choice/Quot.sound and the
explicitly classified sorryAx occur. Imported semantic tests reject0 and
X²+1, accept repeated-root(X−1)² and constant1, check all twelve actual table
memberships, and print complete recovered/asymptotic types. These tests do not
prove hyperbolic infinite tails or table minimality. Generated `.olean` files
are temporary compiler artifacts, removed after all checks.

For each of `Experiments.py`, `DongJiExperiments.py`, `CraigPunExperiments.py`:

```sh
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python \
  /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Enumerative/FILE.py
```

**All exit0** in actual Sage10.9. Accepted known false table diagnostics remain
present, not treated as successful conjectures. Dong–Ji centers1..2000 retain
no counterexamples in its claimed ranges. New exact Craig–Pun run:

* DP coefficients0..604, k=2,3,4,5;
* literal partition iteration and two generating products agree0..30;
* distinct/odd count equality checked0..30 without object equality;
* exact rational-polynomial/gcd/PARI Sturm root tests at shifts0..600 for
  all twelve (k,d) pairs, accepting multiplicity;
* signed LC/cubic centers1..600 agree with degree2/3 root tests;
* all twelve table predecessors fail; cutoffs pass; no subsequent failures
  through600; assertions make any boundary discrepancy a script failure;
* final **status=PASS**,0.679170seconds,109stdout lines.

Full logs: `/tmp/enumerative-round3-{partition,dongji,craigpun}-sage.log`.
Hashes, interpreter identity, outputs and ranges are retained in the experiment
report. A finite last failure plus observed tail is NOT universal leastness.

Actual repository schema validation and merge (not a hand-rolled substitute):

```sh
python3 Programs/ConjectureMining/ledger.py --repo "$PWD" validate --json
python3 Programs/ConjectureMining/ledger.py --repo "$PWD" \
  merge --output /tmp/enumerative-round3-merged.json
python3 Proofs/Sorry/Mining/Enumerative/Round3Validate.py \
  --lean-log /tmp/enumerative-round3-partition-lean.log \
  --lean-log /tmp/enumerative-round3-dongji-lean.log \
  --lean-log /tmp/enumerative-round3-craigpun-lean.log \
  --semantic-log /tmp/enumerative-round3-semantic-lean.log \
  --experiment-log /tmp/enumerative-round3-craigpun-sage.log \
  --ledger-log /tmp/enumerative-round3-ledger.json \
  --merged /tmp/enumerative-round3-merged.json \
  --source /tmp/yah/dl/01a17150-ed55-71aa-ab8a-e84987b5d2e7/arXiv-1911-05264/main.tex
```

`validate --json` output is captured in the named ledger-log file before the
supplementary command. Actual global validation covers all3team manifests:
29 formalized_sorry,21blocked,9duplicate,1refuted,0proved; diagnostics empty.
Those global counts differ correctly from this team's local counts above.
Merge preserves every exact local claim, including statuses, history and
notes. The supplementary script also enforces old artifact hashes, full old
record preservation, complete theorem/report sets, exact sorry dependency
classification, semantic/finite checks and primary bytes/hash.

The first supplementary run failed ONLY because it assumed wc-l's988newline
count equaled Python splitlines: source has no terminal newline and therefore
989logical lines. SHA256/50773bytes were unchanged. The parent inspected the
bytes, corrected the check and new documentation, and retained the initial
failure in `/tmp/enumerative-round3-validation-source-linecount-failure.log`.
This was not a missing source page, changed theorem or masked compiler failure.

## Independent source-to-code challenge

The separate resumed read-only reviewer compared the original full primary,
actual new count/Jensen/minimum definitions, all theorem clauses, experiment
code and completed manifest. Its preliminary final assessment found **no
consequential statement-fidelity defect**, explicitly validating all12cells,
root multiplicity, parameter order, count convention, signed formulas,
inclusive minima, recovery reindexing and all six combined minimum clauses.
It independently compared old23claim records and confirmed that ONLY the
four documented recovery fields changed, with exact original-note prefixes.

The actionable review finding was documentation freshness after the two parent
helper additions: old24/2 counts had to become26/4 and the recovery table had
to mention the reindexed and combined helpers. Both were fixed in
`CraigPunLeanChecks.md` and `CraigPunInventory.md`, including commands and final
axiom status. Parent inspection additionally corrected the experiment's
“after Corollary1.3” location to Remark1.3 after Corollary1.2 and strengthened
predecessor assertions. Independent final sign-off is recorded below; no metadata retrieval claims
are promoted to primary verification.

## Durable frontier and remaining mathematical obligations

No additional source was selected. Existing actionable records now distinguish
explored primary recovery from still blocked method questions. The next
bounded round can follow **R4-CP-table-tails** (prove effective tails plus
preceding failure), **R4-CP-ordinary-cutoff-meaning** (prove denominator
positivity and any source-convention bridge), **R4-CP-later-kregular** (retrieve
the exact2025citing primary before claiming present-day open status), or
**R4-CP-trends** (retain fixed parameters and convergence modality). The OEIS
negative attempt is explicitly recorded, not silently retried as discovery.

Other proof obligations remain: Euler cardinality bijection, quadratic/cubic
discriminant equivalences, historical infinite tails and all minimum/asymptotic
admissions. Vague growth/analogy prompts remain blocked rather than weakened.
Source Hermite positive-definite/simple-root error and publisher/v4 cubic
cutoff discrepancy remain recorded. These are transparent mathematical or
retrieval boundaries, not unfinished integration fixes. Elaboration, exact
bounded experiments, axiom dependency audit, source fidelity and schema
validation are separately evidenced above.

## Final independent sign-off and integrated completion

The resumed reviewer finalized: **“no actionable semantic defects remain.”**
It confirmed the documentation fixes, the complete original-source/actual-code
correspondence, and original23record preservation. It inspected the actual
parent final compiler/axiom/experiment logs, without claiming its own compile.
Reviewed Lean SHA256:
`f9b01eb34baadf3e3302dc1d7f5e5dd4da8fd1977089ba27600f0896fc609b7c`.
Reviewed manifest before completion-check appends:
`c67e3ab66f56abd7584ab8714e620b6ece1fc03b5dc6db06884f00ccd45af040`.
No mathematical declaration or claim changed after that review.

Actual ledger validation, merge and supplementary preservation/axiom/source
audit all exited0 after the inspected source newline-count correction. Every
supplement output line is PASS; diagnostics empty. All requested integrated
evidence layers are complete; there are no known pending integration fixes.
Remaining mathematical admissions and blocked research questions are explicitly
retained, not described as completed proofs. The accepted working-copy subtree
is ready for harness snapshot; no revision or adoption operation was performed.
