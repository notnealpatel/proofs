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
