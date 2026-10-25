# Graphs cumulative campaign — round 3

## Final coverage disposition

Followed the recorded CHVT frontier and made bounded actual OpenAlex queries.
Known primary retrieval routes failed: CHVT remains retrieval-blocked, not
conjecture-free. The single fallback, GGR's Torino42(2) **1984** ten-page primary
announcement, was completely inventoried; it is not the later1986 full paper.

**Round3 completes zero new full-source formalizations.** Its four precise
original source claims (IGC, CMT, two historical resolved threshold values) are
**blocked**: no proved equivalence relates the retained chart specializations
to the complete projective source statements. Their original statement fields
are unchanged. Four specialized declarations in `GGR1984.lean` remain useful
partial artifacts with explicit admissions, separately accounted from completed
source coverage; no formalizes edge claims otherwise. Over finite fields the
threshold gap is substantive: three points of P¹(F₂) cannot fit in an affine
chart with only two rational points. See `Round3Review.md` and `Round3Lean.md`.

* **Cumulative source inventory:22 items =5 accepted formalized_sorry +17 blocked**;
  zero proved/refuted/duplicate source claims. Three papers completely
  inventoried plus one retrieval exclusion. Two accepted OEIS seeds retained.
* **Lean trust inventory:5 accepted source admissions +4 separate specialized
  admissions;41 proved support theorems** (28 accepted +13 new). The new auditor
  additionally checks35 named objects. No support fact depends on sorryAx.
* `MonomialGraphs.lean` is byte-identical to the accepted base. New objects are
  actual homogeneous evaluation kernels, variable-product shadows, quotient
  reductions and socles; the missing source-invariant and chart bridges remain
  explicit blockers, not assumed support theorems.
* Exact Sage10.9/QQ experiments retain18 configurations and actual multiplication/
  socle certificates independently checked with Fraction arithmetic. All pass;
  finite witness evidence does not prove genericity, full coverage or any source
  conjecture. The 0D source counterparts are properties, not universal claims.

Key artifacts: `Round3SourceInventory.md`, `Round3Novelty.md`, `Round3Lean.md`,
`Round3Experiments.md`, `Round3Review.md`, documentation/OpenAlex JSON evidence,
`round3_experiment.py` and results/log, `audit_round3_axioms.py`, both round3 Lean
logs, `round3-ledger-validation.json`, cumulative `manifest.json` and `Research.md`.
Final execution outcomes are recorded below.

```sh
python3 Proofs/Sorry/Mining/Graphs/audit_round3_axioms.py
python3 Proofs/Sorry/Mining/Graphs/audit_axioms.py
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/Graphs/round3_experiment.py
python3 Programs/ConjectureMining/ledger.py --repo . validate --json
```

## Final observed validation

Both Lean auditors were rerun **after** the comment/accounting corrections and
exited0; full logs confirm the support/admission separation above. The actual
ledger validator exited0 with **no diagnostics**; `round3-ledger-validation.json`
contains repository-wide totals for3 manifests, not Graphs-only totals. The
Graphs-specific preservation checker asserts5 formalized_sorry +17 blocked,
checks all6 GGR source statement fields are unchanged from the pre-correction
snapshot, and verifies accepted objects/records are preserved:

```sh
python3 Proofs/Sorry/Mining/Graphs/round3_preservation.py > Proofs/Sorry/Mining/Graphs/round3-preservation-check.json
```

All19 untouched accepted files are byte-identical, including MonomialGraphs.lean;
old README text is retained verbatim and Research as a prefix. The one old BV
note is only appended. New files and explicit writes are Graphs-only; the saved
jj diff inspection explicitly records its --ignore-working-copy snapshot limit.
JSON/Python syntax and absence of binary/cache deliverables were also checked.

The finite round ends here without selecting further papers. Future work should
address the explicit full-projective/invariant-bridge blockers; source retrieval
leads remain frontier records, not work completed in this round. No root imports,
configuration changes or trunk adoption are included. Historical records follow
verbatim, with their own round-local counts and then-actionable frontiers.

---

# Graphs cumulative campaign — rounds 1–2

## Current round-2 result

* Followed the accepted arXiv:1109.5847 frontier and completely inventoried
  **v2 (2013-05-28)**, *Revisiting the spreading and covering numbers*.
* **No new precise conjectural assertion** was invented. Six new source items
  are blocked: one ambiguous explicit question, one named-only historical
  conjecture, and four underspecified prose directions. The explicit-bijection
  question confuses a family of maximal sets with an optimum size; literal
  family readings fail at degree one. Its intended explanatory meaning remains
  unresolved, so the source question itself is **not marked refuted**.
* Reused the existing exponent graph and attained extrema. Added the proved
  chain `dominationNumber ≤ independentDominationNumber ≤ independenceNumber`,
  an inclusion-maximal predicate, maximum-implies-maximal, and the
  maximal-independent / independent-dominating equivalence.
* **Cumulative: 16 inventory items = 5 formalized with `sorry` + 11 blocked;
  28 proved support theorems = 24 accepted + 4 new.** The original five source
  assertions and their types are unchanged; none is claimed proved.
* Verified one new primary repository OEIS seed **A053307** and canonical
  auxiliary A000330/A006527 records, including offsets and parity shifts.
  A297557 counts optimizers; A053307 is an optimum size / matrix-orbit count.
* Exact Sage enumeration for `n=4`, degrees `0..3` is independently checked
  against every vertex subset. This is bounded diagnostic evidence, not an
  infinite proof. Actual integrated Lean elaboration, all-theorem `sorryAx`
  audit, and independent source-to-Lean review pass.

Round-2 artifacts:

* `Round2SourceInventory.md`: complete primary-text inventory, source map,
  all blocked clauses and competing interpretations.
* `Round2Novelty.md`: bounded corpus statement/ID searches and canonical OEIS
  definitions, offsets, links, retrieval paths/hashes, and substantive near hits.
* `Round2Support.md`, `Round2Review.md`: actual compiler/API evidence and
  independent semantic/dependency review.
* `round2_experiment.py`, `round2-experiment-results.json`,
  `round2-experiment.log`: exact executable checks and complete finite witnesses.
* `round2-sagedoc.json`, `round2-openalex.json`: documentation and bounded
  citation-neighborhood evidence, including a primary/index discrepancy.
* `round2-lean-check.log`: final explicit-autoImplicit Lean/axiom diagnostics.
* `manifest.json`, `Research.md`: cumulative records with all round-1
  provenance retained and an actionable round-3 frontier.

Round 3's selected, **not yet read**, neighbor is Carlini–Ha–Van Tuyl,
*Computing the spreading and covering numbers*, DOI
`10.1081/agb-100107953`. It is evidenced by both the primary citation and the
bounded index return. Retrieve and completely inventory it before choosing a
new formalization; no conjecture in it is presumed.

## Accepted round-1 record (historical, retained below)

# Graphs campaign — round 1

## Deliverable

One OEIS seed (**A297557**) and one fully inspected selected primary paper
(**Machacek, arXiv:2010.11112v2**) produce a coherent batch:

- **10 source inventory items:** four labeled conjectures, one historical Wagon
  conjecture, and five prose open requests/knowledge gaps.
- **All five precise conjectures formalized with `sorry`** in
  `MonomialGraphs.lean`. No infinite conjecture is claimed proved.
- **24 sorry-free support theorems**, covering the finite graph construction,
  actual optimum independent subsets, positivity, domination, attainment, and
  minimality of both domination invariants. Axiom audit checks transitive
  dependencies, not just absence of literal `sorry`.
- Five prose entries remain explicitly **blocked because underspecified**, not
  because their precise mathematical assertions were too hard to state. They
  ask for values/formulas, unspecified larger-parameter analogues, further
  computation without a terminal bound, or report source-time lack of formulas.
  Inventing a candidate closed form would misrepresent the paper. Bounded
  experiments make partial progress on its computation request.

`manifest.json` is the machine-readable ledger. `SourceInventory.md` maps every
claim and documents source errors; `Research.md` preserves retrieval and actual
citation-edge provenance. Inventory completeness concerns the selected arXiv v2
text only. Extracted `refs.bib` was unavailable, and a five-neighbor OpenAlex
query does not establish exhaustive literature coverage or present-day status.

## Mathematical semantics

`Vertex n d` is a finite type of labeled nonnegative exponent vectors of sum
`d`, using `Fin (d+1)` coordinates. Adjacency means that the coordinatewise
maximum has total `d+1`, exactly the source monomial-LCM condition. The code
proves symmetry and looplessness. `a n d` counts **all maximum-cardinality
independent vertex subsets**, not merely maximal sets and not symmetry orbits.
Domination is closed-neighborhood domination. Both minima are defined over
nonempty candidate collections and proved attained, without default optima.
Thresholds retain the source quantifier order and dependence on `n`.

## Checks

From the repository root:

```bash
lake env lean Proofs/Sorry/Mining/Graphs/MonomialGraphs.lean
python3 Proofs/Sorry/Mining/Graphs/audit_axioms.py
SAGEDOC_PYTHON=/opt/sage-10.9/bin/python /opt/sage-10.9/bin/python Proofs/Sorry/Mining/Graphs/experiment.py
python3 -m json.tool Proofs/Sorry/Mining/Graphs/manifest.json
```

Lean compilation and the axiom audit pass. `lean-check.log` retains diagnostics:
exactly five admitted source assertions depend on `sorryAx`; the other 24
named theorems do not. Four unused-section-variable linter warnings are
nonfatal. The audit uses an exact source copy under `/tmp` followed only by
`#print axioms`, avoiding any dependency on an unbuilt local `.olean`.
`autoImplicit=false` is explicit in the module as well as the existing project
configuration.

The Sage-Python run passes in approximately 7.3 seconds. All reported optima and
counts use exact elementary enumeration, not unverified solver heuristics:
22 MIS cases, 11 independent all-subsets cross-checks, and 20 domination cases.
See `Experiments.md` and executable `experiment.py`; `experiment-results.json`
retains bounded witnesses, software identity, counts, and timings.

## Finite findings (not infinite proofs)

- `a_3(d)`, `d=0..11`:
  `1,3,1,1,1,27,2,28,32,1,27,27`.
- `a_4(d)`, `d=0..5`: `1,4,1,80,1,944`.
- `a_5(d)`, `d=0..3`: `1,5,1,705`.
- Domination equals independent domination for all `1≤n≤4`, `0≤d≤4` tested.
- The source six-vertex **induced subgraph** has `γ=2` and `i=3`, validating its
  non-domination-perfect witness, not refuting the whole-graph equality claim.
- The printed `α_5` prefix omits/misindexes an initial `1`; computed
  `α_5(0..3)=1,1,5,7`. The source `α_3` ceiling formula explicitly excludes
  `d=2,4`, whose actual values here are `3,6`.

## Scope, integration, and round-2 frontier

Only new files under `Proofs/Sorry/Mining/Graphs/` are owned by this batch. No
root configuration, build umbrella, shared trunk, or pre-existing source was
modified. Direct file checks are intentional; no root build target was added.
Three bounded descendants handled full reading, Lean writing, and exact
experiments; a separate read-only reviewer checked semantic fidelity. The
independent review found no high- or medium-severity defects: all five source
assertions, graph conventions, optimum counts, and quantifier orders were
faithful. Its sole low-severity finding was an overstatement in the
`pureVertex` comment; that comment now claims only the explicit pure-power
vertex construction, not a formally proved equivalence with unrestricted
natural-valued exponent vectors. No mathematical definitions or assertions
needed changing. Focused compilation and the complete axiom audit were rerun
after this correction; the accepted campaign `ledger.py` validator also passed
(see `ledger-check.json`).

Next bounded investigations are in `manifest.json`: retrieve the actual cited
spreading/covering paper (known arXiv:1109.5847); inspect original Wagon chess
sources and degree shifts; inspect the sole returned indexed citing paper on
rainbow coloring before selecting it; and check published versions/corrigenda
for the full reading's genuine deletion-isomorphism errors. Those proof errors
are **not** silently repaired or imported as verified supporting proofs.

ROUND3 COVERAGE CAUTION: independent review passes the chart-specialized statements, not full arbitrary-field projective equivalence. Finite-field threshold examples may have no chart representative (all3 points of P¹(F₂),n=1,s=3,d=2). This is an explicit remaining formalization blocker, not a refutation or a source proof. See Round3Review.md and the projective-coverage frontier.

## ROUND4 — two full-projective threshold encodings recovered

This section supersedes the preceding round3 **coverage status for the two
historical equality thresholds only**. It does not erase that correction or
claim to prove the source results. No new seed/paper is selected.

`GGR1984Projective.lean` covers arbitrary fields, nonzero pairwise
nonproportional projective representatives, original all-degree generic
s-position, `n≥1`, `s>n`, least cutoff `d`, and `s=choose(d+n,n)`.
A common hyperplane over `K(T)` handles finite configurations with no chart over
K; its normalization and elementary geometry support are proved. Conclusions
use the genuine ORIGINAL ideal quotient `I/(Σ_i X_i I)` and ORIGINAL-ring
Koszul `H_n`, not just selected graded dimensions. Finite-dimensionality is an
explicit requirement with admitted proofs. Structural and invariant-comparison
bridges are explicit theorem-body admissions, never admitted definitions.

Independent exact-final-code review authorized both recoveries only after an
initial review had rejected missing actual-invariant statements. See
`Round4Design.md`, `Round4Review.md`, and `Round4Lean.md`. The completed full-source
encodings (NOT proofs) are:

* `GGR1984.Projective.threshold_generator_count`;
* `GGR1984.Projective.threshold_cohen_macaulay_type`.

**Current cumulative Graphs source status:22 claims =7 formalized_sorry +15
blocked; proved=0. Round4 completes2 encodings, leaves0 of its two targets
blocked, and proves0 source assertions.** Generic strict IGC/CMT and both
qualitative GGR entries remain blocked; four round3 chart admissions remain
separate partial artifacts.

Final exact axiom audit passes:39 new theorems split24 admission-free support,
10 local admitted bridges,3 derived admission-dependent numerical lemmas,2
admission-dependent source assertions;32 new objects are admission-free.
Together with the older modules,65 support theorems are audited admission-free
(28 graph+13 chart+24 projective). This support count is not a source-completion
count. Normal canonical Lake builds and both legacy audits pass. Reproduce:

```sh
python3 Proofs/Sorry/Mining/Graphs/audit_round4_axioms.py
lake build Sorry.Mining.Graphs.GGR1984 Sorry.Mining.Graphs.GGR1984Projective
python3 Proofs/Sorry/Mining/Graphs/audit_round3_axioms.py
python3 Proofs/Sorry/Mining/Graphs/audit_axioms.py
/opt/sage-10.9/bin/python Proofs/Sorry/Mining/Graphs/round4_experiment.py
python3 Proofs/Sorry/Mining/Graphs/round4_preservation.py
python3 Programs/ConjectureMining/ledger.py --repo . validate --json
python3 Programs/ConjectureMining/ledger.py --repo . merge --output Proofs/Sorry/Mining/Graphs/round4-merged-ledger.json
```

Exact Sage10.9/Gauss–Jordan finite checks include all P¹(F₂), a six-point subset
of P²(F₂) (all7 such subsets checked generic), all P¹(F₃), and `d=1`
thresholds; no-common-chart obstructions and true quotient/socle computations
pass. These bounded checks do not discharge any universal Lean bridge.
See `Round4Experiments.md` and the complete code/results/log.

All accepted files retain mathematical content. The only authorized accepted
code exceptions are the canonical Sorry import in `GGR1984.lean` and the matching
round3 auditor import-path/Lake-environment fix, with checks unchanged. The
preservation script verifies those exact exceptions, unchanged statements and
history, no new seed/paper, two reviewed status transitions and subtree scope;
its jj stored-snapshot caveat is explicit. New proof work should target the
named scalar-extension, total-generator, finiteness, regular-reduction and
Koszul/socle bridges rather than claiming the numerical results are proved.
