# Bounded mining campaign closure snapshot

This snapshot covers NumberTheory round 4, Enumerative round 6, and Graphs
round 4. Enumerative round 6 is a narrow statement-coverage correction to
round 5, not another discovery round. Work is checkpointed; this directory
is not a continuously running research service.

## Source-record accounting

| Team | Records | Admitted statements | Proved | Refuted | Blocked | Duplicate |
|---|---:|---:|---:|---:|---:|---:|
| NumberTheory | 62 | 32 | 0 | 0 | 20 | 10 |
| Enumerative | 55 | 23 | 0 | 3 | 15 | 14 |
| Graphs | 22 | 7 | 0 | 0 | 15 | 0 |
| **Total** | **139** | **62** | **0** | **3** | **50** | **24** |

These are source records, not 139 independent conjectures. Historical resolved
results, duplicated statements, and open problems are distinguished in the
individual inventories. An admitted statement is not a proof. In particular,
this campaign has not proved any of its positively asserted source conjectures.

The three refuted records have different evidence:

- Roy's literal binary m-ary table has an admission-free Lean counterexample.
- A211480's literal joined Etienne formula is refuted by an admission-free
  counterexample to its final-floor clause at index 1.
- A211480's literal generating function has coefficient 0 at index 1, whereas
  the actual count is 3. The count is Lean-proved, and the coefficient was
  checked exactly outside Lean. No formal power-series refutation is claimed.

The A211480 defects concern the literal formulas at the corrected offset.
They do not refute the signed-triple/three-part-partition conjecture or the
separate Barker recurrence. Both of those precise universal statements are
now encoded with explicit admissions.

## Admission-free mathematical results

| Team | Admission-free theorem/lemma results |
|---|---:|
| NumberTheory | 83 |
| Enumerative | 60 |
| Graphs | 65 |
| **Total** | **208** |

These counts aggregate the final team axiom audits. They include supporting
lemmas, boundary cases, conditional results, and the two formal refutations
above. They are not counts of solved conjectures or mathematically independent
results. Definitions and derived results depending on `sorryAx` are excluded.
Ordinary Lean foundations such as `propext`, `Classical.choice`, and
`Quot.sound` are allowed.

Highlights:

- Actual Euclid–Mullin/Chua recurrence invariants, graph-path invariants, and a
  conditional prime-factor-set/Sylvester product identity. The latter does not
  invoke the admitted universal Sylvester squarefreeness conjecture.
- A211480's actual partition/conjugation/multiplicity bridge, weighted-lattice
  recurrence and residue formula, and bad-region cardinalities/disjointness.
  The exhaustive signed-box decomposition remains unpaid.
- Genuine graph independence/domination support and projective evaluation,
  ideal-quotient, and Koszul-complex support. Both projective threshold
  statements now have full arbitrary-field domains, not just affine-chart
  specializations. Their structural and finiteness bridges remain admitted.

## Verification and limitations

After integrating all mathematical batches, the parent ran:

1. All 12 ledger unit tests: Passed.
2. Current repository-wide ledger validation: Passed, three manifests, no
   diagnostics, with the counts above.
3. Current repository-wide ledger merge: Passed.
4. Normal canonical Lake builds for **all 31** `.lean` modules directly in
   the three team subdirectories, including checks and probes: Passed.
   `LEAN_PATH` was removed from the environment; root configuration was not
   changed. Intentional admission warnings remain.

Parent integration checks also reran the NumberTheory round-4 receipt gate,
Enumerative round-4/5/6 gates at their respective snapshots, and Graphs
round-4 and corrected legacy axiom auditors. Independent source-to-code
reviews and exact experiments are retained in the team evidence. Source
review, compilation, axiom auditing, finite experimentation, and schema
validation establish different facts and must not be conflated.

Old validators and logs intentionally preserve their historical snapshots.
Do not claim an old round-specific validator passes a later cumulative
manifest. Retained team ledger logs can also predate concurrent integrations.
For current global counts, rerun the ledger. NumberTheory's round-4 validator
and Enumerative's round-6 validator accept external fresh ledger/merge paths.

Reproduce the global build from the repository root:

```sh
python3 -B -m unittest Programs/ConjectureMining/test_ledger.py
python3 -B Programs/ConjectureMining/ledger.py validate --json
python3 -B Programs/ConjectureMining/ledger.py merge --output /tmp/mining-merged.json
python3 - <<'PY'
from pathlib import Path
import os
import subprocess
files = sorted(Path('Proofs/Sorry/Mining').glob('*/*.lean'))
modules = ['.'.join(p.with_suffix('').parts[1:]) for p in files]
env = dict(os.environ)
env.pop('LEAN_PATH', None)
subprocess.run(['lake', 'build', *['+' + m for m in modules]],
               env=env, check=True)
PY
```

## Focused continuation points

- **Enumerative:** Finish A211480's signed/nonnegative coordinate bijection and
  exhaustive good/bad decomposition, then reuse the proved residue formula and
  partition bridge. The Barker recurrence now needs a proof, not a statement.
  See `Enumerative/A211480ProofRoute.md` and `Enumerative/Round6Review.md`.
- **NumberTheory:** Prove CV certificate soundness independently of termination,
  or legal-root CRT/enumeration converses. Preserve the finite-seed ambiguity;
  graph coverage alone does not imply the stronger path assertion. See
  `NumberTheory/Round4Outcome.md` and the cumulative frontier.
- **Graphs:** Pay the explicit projective structural/finiteness bridges.
  Strict generic IGC/CMT and qualitative source questions remain blocked.
  The four old affine-chart statements remain specializations, not four
  additional completed source claims. See `Graphs/Round4Review.md`.

No additional source selection is required to resume these proof obligations.
Primary-source inventories, histories, failures, corrections, and deferred
citation/OEIS leads remain in the cumulative team manifests and reviews.
