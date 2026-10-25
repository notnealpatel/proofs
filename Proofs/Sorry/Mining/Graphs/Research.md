# Graphs mining, round 1: source graph and reproducibility

## Selected seed and primary source

* **A297557**, <https://oeis.org/A297557/internal>, retrieved successfully (HTTP 200). Its name is “Number of maximum independent vertex sets in the n-triangular grid graph”; offset `0,2`. Its formula comment attributes to Andrew Howroyd (2018-01-01): `a(n) = a(n-3)` for `n >= 12`. The entry links directly to Machacek's paper. The paper's degree parameter `d` agrees with this entry's index, starting `1,3,1,1,1,27,2,28,32,1,27,27,...`.
* **John Machacek, Unique maximum independent sets in graphs on monomials of a fixed degree**, <https://arxiv.org/abs/2010.11112v2>, v2, 2021-03-14 (v1 2020-10-21). DOI <https://doi.org/10.1016/j.procs.2021.11.036>; OpenAlex `W3094248273`. The arXiv landing page says a shortened version was accepted to XI LAGOS 2021; this inventory concerns the **arXiv v2 text**, not a claim that all versions are identical.
* Retrieved directly using `tool_arxiv` once its known identifier was available. Full source `main.tex`, 767 lines, SHA256 `62a96860ebab941c105754ef33d5c8be8f54fcfbf97990b5fe1a818548037c3f`. Source downloads are not committed. See `SourceInventory.md` for the complete read and locations.

## Discovery and actual indexed edges

OpenAlex topical search `OEIS conjecture graph independent sets maximal independent sets` returned five works. It led to `W3094248273`, whose typed retrieval references included `arxiv:2010.11112`, and also to `W4403170989` (arXiv:2311.15334). The latter was fetched and **screened only**, not selected; its full inventory is outside this batch. No claims of exhaustive topical discovery or complete reading of that second paper are made.

For the selected paper the OpenAlex references call returned the **first five valid distinct indexed references** of an advisory count of 15, in provider order, with `truncated=true`:

1. `W170212537`, DOI `10.4169/college.math.j.44.4.307`, *Domination and Independence on a Triangular Honeycomb Chessboard*.
2. `W1495488601`, arXiv `1109.5847`, *Revisiting the spreading and covering numbers*.
3. `W1995459638`, DOI `10.1016/0012-365x(78)90105-x`, *On domination and independent domination numbers of a graph*.
4. `W1997787124`, DOI `10.1002/jgt.3190030306`, *Graph-theoretic parameters concerning domination, independence, and irredundance*.
5. `W2003036858`, DOI `10.1081/agb-100107953`, *Computing the spreading and covering numbers*.

The citers call (limit five, newest first) returned one indexed citing work: `W4415018229`, DOI `10.1007/s13370-025-01381-y`, *The rainbow connected number of several infinite graph families* (2025). This is an **indexed citation edge only**; its primary text was not selected or read, and no theorem or conjecture is inferred from its title or abstract. These five-neighbor reference/citer queries are nonexhaustive literature traversal. Indexed citation coverage is not proof of absence of subsequent resolutions.

## Conventions and boundaries

The graph has nonnegative exponent tuples summing exactly to `d`; this faithfully encodes monomials independently of the underlying coefficient field. Variable names are labeled. Adjacency is degree of least common multiple `d+1`, equivalently Manhattan distance two. This is a finite simple undirected loopless graph. Maximum independent **vertex subsets** are counted separately, not as automorphism or isomorphism classes. Maximum cardinality is not mere inclusion maximality. Domination uses the closed-neighborhood convention (vertices in the dominating set dominate themselves). Independent domination minimizes among independent dominating sets; it is not the independence number.

Natural-number degree includes zero. The principal conjectures restrict `n >= 1`; order-zero conventions are not used to evade them. Eventual `n`-periodicity means equality after shift `n`, not that `n` is the least period. The historical Wagon formula is restricted to `d >= 14`, so its numerator is nonnegative there; any use of natural subtraction/division must respect that bound.

## Tools

`leandoc` and `sagedoc` are installed. Focused `leandoc SimpleGraph.IsIndepSet` returned the real signature and source (`Mathlib/Combinatorics/SimpleGraph/Clique.lean:845`); `leandoc SimpleGraph` returned the symmetric irreflexive relation structure. Concept search was extremely verbose, so subsequent API work uses focused exact lookups and compiler probes. `leandoc --help` is treated as an exact identifier miss, not a CLI diagnostic or evidence of tool unavailability. `SAGEDOC_PYTHON` was initially unset; `SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Graph` returns an exact JSON envelope with the Graph constructor and its full documentation. Computation details and actual interpreter identity are recorded separately.

Lean toolchain is `leanprover/lean4:v4.33.0-rc1`; project `lakefile.toml` already disables `autoImplicit`. New modules also set `autoImplicit false` explicitly. No build umbrella or root configuration changes belong to this batch.

---

# Round 2 continuation: spreading/covering neighbor

## Frontier followed, source identity, and complete coverage

Round 2 began with the accepted frontier above, not a new topical search.
`tool_arxiv 1109.5847` directly retrieved Ben Babcock and Adam Van Tuyl,
*Revisiting the spreading and covering numbers*. The canonical landing page
<https://arxiv.org/abs/1109.5847> returned HTTP 200 and identifies the selected
text as **v2, 28 May 2013** (v1: 27 September 2011). It describes v2 as a
substantial rewrite; the arXiv identifier's 2011 year is not the selected
version date. The entire extracted `paper.tex`, lines 1–633, was read in order,
including proof, pseudocode, tables, unsuccessful attack, and bibliography.
SHA256: `685978c60c95a756b3f03500c1308a46ef7a7f3d5674d48d1ee54b0476dc0ac2`.
`Round2SourceInventory.md` retains the detailed coverage and exact locations.

This text has **one explicit question (Section 3, Question 3.2)** and no used
`conjecture` environment. We conservatively inventory six items: that question,
a historical Ideal Generation Conjecture that is **named but not stated**, and
four prose research directions. All six are blocked for absent specifications
or source ambiguity. This is a complete inventory of this selected v2 text,
not a full literature survey, and not a claim that every historical item
remains open today. No second new question-bearing paper is inventoried in
this round.

## Meaning, reuse, and why no new conjectural theorem was manufactured

The paper's `S_n(d)` is exactly the accepted `MonomialGraphs.graph n d`:
labelled exponent vectors of total degree `d`, adjacent when their LCM degree
is `d+1`. Its spreading number `alpha_n(d)` is
`MonomialGraphs.independenceNumber (MonomialGraphs.graph n d)`. It is **not**
`MonomialGraphs.a n d`, which counts maximum independent sets. The source
Lemma 2.3 identifies spreading with the size of a largest inclusion-maximal
independent set, hence the usual independence number. Covering `rho_n(d+1)`
uses degree-`d` monomials/upward cliques covering degree `d+1`; it is not the
round-1 domination number.

The source proves a numerical theorem: `alpha_4(d)` equals the number of
nonnegative-integer `2×2` matrices of entry sum `d`, modulo independent row
and column permutations. It then asks for an **explicit bijection** but says
“the maximal independent sets” (a plural family) and “the number” of matrices
rather than specifying the types to be bijected. Maximal was explicitly
defined as inclusion-maximal. Neither the family of maximal sets nor the
family of maximum sets has the required cardinality: at `d=1`, the graph is
`K_4`, there are four sets in either family, and only one matrix orbit.
Repairing this to vertices of one maximum set changes the question, and bare
existence of an equivalence already follows from the numerical theorem; it
would erase “explicit” rather than formalize the requested explanation.
A canonical independent orbit-transversal repair is also false at `d=2`.
Consequently Question 3.2 remains **blocked**, not silently weakened, not
asserted with `sorry`, and not declared refuted as an intended research
question. The known numerical theorem is not relabeled an open conjecture.

The accepted module receives only focused reusable support, before
`end FiniteGraph`, with all old bytes retained:

* `dominationNumber_le_independentDominationNumber`;
* `independentDominationNumber_le_independenceNumber`;
* `IsMaximalIndependent`, explicitly inclusion-maximal;
* `maximumIndependentSet_isMaximalIndependent`;
* `isMaximalIndependent_iff_isIndependentDominating`.

There are four new support **theorems** and one predicate. The support is
about actual finite `SimpleGraph`/`Finset` objects, uses the accepted attained
optima, and introduces no axioms or `sorry`. This clarifies precisely the
maximal-versus-maximum distinction that blocks the source question. Existing
five conjecture types and proofs are unchanged.

## Actual indexed citation neighborhood and its limitation

For selected OpenAlex work `W1495488601`, the references query returned the
first five valid distinct IDs in provider order, advisory count **5**,
`truncated=false`. That is a bounded index result, **not** evidence that it
matches every reference in every version:

1. `W1990461097`, DOI `10.1006/jsco.1998.0247`, *An Algorithm to Calculate
   Optimal Homogeneous Systems of Parameters* — **metadata-only discrepancy**:
   this title is not in the selected v2 bibliography.
2. `W2003036858`, DOI `10.1081/agb-100107953`, *Computing the spreading and
   covering numbers* — work confirmed in the primary introduction and
   bibliography (the DOI comes from the index).
3. `W2027742133`, DOI `10.1016/s0022-4049(97)00215-6`, *Generating monomials
   in dimensions three and four* — named in the primary bibliography.
4. `W2053808198`, DOI `10.1016/0022-4049(86)90029-0`, *Monomial ideals and
   points in projective space* — primary bibliography and historical IGC lead.
5. `W2133811822`, DOI `10.1016/0022-4049(94)00131-3`, *A combinatorial problem
   involving monomial ideals* — named in the primary bibliography.

The primary bibliography actually has seven entries (including software,
OEIS, and Villarreal's book). The indexed extra is not promoted to a verified
physical citation. The newest-first citers query, limit five, returned one
work, `W3094248273`, the already accepted Machacek paper, with the selected
seed in its indexed reference list; advisory count **1**. Neither this return
nor any empty neighborhood establishes the absence of later resolutions.
`round2-openalex.json` retains a bounded query summary with IDs, typed
retrieval locators, ordering, counts, and coverage. Historical round-1 edges
in the cumulative manifest retain their original retrieval-time evidence;
new round-2 edges distinguish primary confirmation from metadata.

## Exact finite challenge and tooling

`SAGEDOC_PYTHON=/opt/sage-10.9/bin/python sagedoc Graph` succeeded; its exact
JSON envelope is `round2-sagedoc.json`. The actual method probe reports
`Graph.cliques_maximal(self, algorithm='native')`, an exhaustive maximal-clique
list, not a heuristic independent-set optimizer. `round2_experiment.py`
constructs the labelled graphs directly and compares native maximal cliques
in their complements with an elementary checker of **every** vertex subset.
It independently enumerates all matrix compositions and four row/column
transforms, validates the orbit partition, and does not quotient by transpose.

| d | vertices | edges | alpha | maximal sets | maximum sets | matrix orbits |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 1 | 1 | 1 |
| 1 | 4 | 6 | 1 | 4 | 4 | 1 |
| 2 | 10 | 24 | 4 | 10 | 1 | 4 |
| 3 | 20 | 60 | 5 | 178 | 80 | 5 |

The run checked 2, 16, 1024, and 1048576 subsets respectively, using Python
3.14.7 / SageMath 10.9, in 0.33253430103650317 seconds.
`round2-experiment-results.json` retains every maximal-set witness and matrix
representative, domains, exact counts, software identity, and diagnostics;
`round2-experiment.log` retains stdout. These checks diagnose literal readings
only; they are not infinite proofs or a resolution of the intended question.

`leandoc` is installed, but this round's attempted exact query
`leandoc Finset.min'_le` was harness-blocked with “the harness must never invoke
the yah binary from a tool; do not retry this command.” It was **not retried**.
This is a documentation-tool limitation, not evidence of API absence. The
writer used the accepted API and an actual compiler probe for
`Finset.eq_of_subset_of_card_le` instead; `Round2Support.md` records it.

The integrated command `python3 Proofs/Sorry/Mining/Graphs/audit_axioms.py`
passes. It now supplies `-DautoImplicit=false` to both actual Lean invocations,
compiles the exact final module, and appends `#print axioms` for all **33** named
theorems to an exact source copy. Exactly the original five assertions depend
on `sorryAx`; all **28** support results, including the four new ones, do not.
Full diagnostics are retained in `round2-lean-check.log`; warnings are the five
expected admits and unused-section-variable lints, not elaboration errors.

## Selected round-3 action

Because this complete paper inventory yields no new **precise conjectural
statement**, the next selected source is the evidenced neighbor **Carlini,
Ha, and Van Tuyl, Computing the spreading and covering numbers** (2001), DOI
<https://doi.org/10.1081/agb-100107953>, OpenAlex `W2003036858`. It is selected
for the next bounded round, **not claimed read or conjecture-bearing**.
Retrieve that known DOI directly, try its indexed CiteSeerX locator if needed,
read the whole primary text, and inventory all explicit questions before
implementation. Its simplicial-complex interpretation of the same alpha/rho
objects is primary-source evidence for selection. Also retain, rather than
overwrite, the older Wagon, rainbow-coloring, and source-error frontiers.
Question 3.2 clarification and the OpenAlex version discrepancy are separate
blocked/frontier actions, not reasons to invent a bijection specification.

## Novelty, OEIS, independent review, and cumulative disposition

The independent novelty auditor searched the accepted-base `Proofs/` and
`Palomar/` corpus by IDs, invariant definitions, weak-composition/LCM graph,
fixed-total matrix action, parity formulas, generating function, initial terms,
and bijection equivalents. The graph and independence-number object already
exist; no matrix-orbit count or bridge statement was found in that inspected
scope. A053307 had only an incidental mention in round-1 search prose.
`Round2Novelty.md` records exact scope and substantive near hits, including
an unrelated private rational sum-of-squares lemma (A000330 arithmetic overlap),
positive-entry determinant matrices, and strong-shift-equivalence matrices.
The parent independently inspected those representative near hits. Absence
of an identifier is not used as absence of a mathematical statement.

Direct canonical OEIS `/internal` fetches all returned HTTP 200:

* **A053307:** fixed-sum nonnegative `2×2` matrices under row/column
  permutations; offset `0,3`; terms `1,1,4,5,11,14,24,30,...`;
  `%C` explicitly identifies `alpha_4(d)` and the parity interleaving;
  `%H` links the selected primary and accepted Machacek paper.
* **A000330:** square pyramidal numbers `n(n+1)(2n+1)/6`, offset `0,3`,
  beginning `0,1,5,14,...`, with a selected-primary link.
* **A006527:** `(n^3+2n)/3`, offset `0,3`, beginning `0,1,4,11,...`,
  with a selected-primary link.

The parent read the actual downloaded canonical `%N/%O/%C/%H` fields.
The correct shifts are
`alpha_4(2q+1)=A000330(q+1)` and `alpha_4(2q)=A006527(q+1)`.
Only **A053307** is added as a new primary repository mining seed;
A000330/A006527 are retained as verified auxiliaries, not inflated into two
additional conjectures. Source line 303's `A053007` is a typo, not a seed.
These claims are scoped repository novelty only, not new mathematics or a
claim of no later bijection.

A separate read-only reviewer independently compared the complete primary
inventory and precise meanings with the Lean additions, compiled the module,
and ran the all-theorem axiom audit. It found no actionable defect and
confirmed the six-item block, finite/empty cases, attained extrema, and
maximal-versus-maximum distinction. `Round2Review.md` records the scope and
actual commands. Parent integration preserves that reviewed Lean file exactly.

Final cumulative inventory for Graphs: **2 inventoried papers, 2 primary OEIS
seeds, 16 source items (5 formalized_sorry, 11 blocked, 0 proved source claims,
0 refuted source claims, 0 duplicate-status items)**. Round 2 contributes six
blocked items and four proved support theorems; the support total is **28**.
No source assertion is promoted to proved merely because it elaborates.
The known source numerical theorem is not recast as an open conjecture.

## Final integrated validation and state

`python3 Programs/ConjectureMining/ledger.py --repo . validate --json` passes,
with no error/warning diagnostics. It sees one present manifest and confirms
`formalized_sorry=5`, `blocked=11`, and zeros for proved/refuted/duplicate source
claims. The only information diagnostics are absent unrelated Enumerative and
NumberTheory manifests. Exact output: `round2-ledger-validation.json`.

An integration-time Python comparison verifies that original seeds, paper,
all ten claims, citation edges, and checks are unchanged; all original
frontier field text remains as a prefix, with round-2 outcomes appended.
Original Research text remains a prefix and the original README remains a
verbatim historical suffix. The accepted Lean file is preserved by a single
support insertion before `end FiniteGraph`; the final file is byte-identical
to the independently reviewed support artifact. The audit-script change is
only the two explicit `-DautoImplicit=false` flags. Final Lean SHA256:
`54f4c65cbf7aa6b9d41891ca5e3bd3a440a8399dc1b681542e9b6fae6b48655c`.

All changes are left in the assigned working copy under
`Proofs/Sorry/Mining/Graphs/`; no root import, build registration, or other
team file is changed. The remaining blocker is source specification, not a
failed elaboration. Round 3 should follow the selected direct citation,
while preserving the bijection ambiguity and metadata discrepancy as visible,
separate actions.


---

# Round 3: recovered source statements, blocked full coverage

Started at accepted round2 base38525c193b5a93778dde2b5f6411eeb44d1bdb8b and
followed CHVT, not an unrelated search. `round3-openalex.json` and
`Round3Novelty.md` preserve actual bounded query directions, IDs, provider
limitations and metadata/primary distinctions. CHVT primary retrieval failed;
it is not treated as conjecture-free. The only fallback GGR1984 canonical
announcement was read completely, including OCR checks; it is distinct from
GGR1986. Source locations, source historical status and non-target extraction
limitations are preserved in `Round3SourceInventory.md`.

The initial round3 manifest mistakenly counted chart-specialized encodings as
formalized_sorry for four full projective claims. The resumed user's coverage
audit rejected that accounting; this correction supersedes those completion
claims rather than weakening the source statements. **All four GGR original
claims are now blocked**, their full statement fields are unchanged, completed
Lean pointers are null, and notes give exact partial module/declaration links.
No full-source equivalence theorem exists for any of them. Four new formalizes
edges were corrected to explicit shared_object/partial-artifact edges.
The source has two further qualitative blocked items; 0D counterparts remain
properties of actual ideals, not invented universally quantified conjectures.

The useful partial module models homogeneous evaluation kernels, actual variable
multiplication, Artinian reduction quotients and annihilated socles. Independent
review approved its explicitly chart-specialized statements, not full-source
coverage. It found a low-severity arbitrary-generatorCount comment overstatement,
corrected without changing definitions or theorem types. Over finite fields a
projective equality-threshold configuration may have no chart representative:
all3 points of P¹(F₂),n1,s3,d2. Thus a blanket coordinate-change equivalence
cannot pay this debt. Other missing bridges include minimal-resolution ranks,
all generator/socle degrees, binomial dimensions and generic-open equivalence.
See `Round3Review.md` and `Round3Lean.md` for exact evidence and blockers.

**Cumulative source status:22 items =5 accepted formalized_sorry +17 blocked;
round3 contributes zero completed original-source formalizations.** Separate
Lean trust accounting:5 accepted source admissions +4 chart-specialization
admissions;41 support theorems (28 accepted+13 new) and35 additional new objects
are audited without inherited admissions. Accepted MonomialGraphs.lean remains
byte-identical. Source inventory completion, restricted elaboration and proof
completion are not conflated. Modern open/resolved status is not established.

The integrated exact QQ experiment already passed18 witnesses with Sage10.9
and independent Fraction arithmetic. leandoc's homogeneousSubmodule exact query
succeeded; sagedoc's matrix query uses explicit SAGEDOC_PYTHON. The original
pre-integration ledger failure (missing pending writer file) and premature
post-comment rerun/final-ledger claims were not counted as success. Both auditors
have now actually rerun after final Lean comments/accounting corrections: exit0.
The actual final ledger validation also exited0, diagnostics=[], saved in
round3-ledger-validation.json; its3-manifest totals are repository-wide, not
Graphs counts. round3_preservation.py and its JSON verify Graphs5/17 statuses,
all six unchanged GGR source statement fields,19 untouched accepted files,
old record preservation and Graphs-only scope (with explicit jj snapshot caveat).
The initial false completion accounting is superseded, not silently retained.

All changes are confined to Proofs/Sorry/Mining/Graphs; no new paper is selected
in this wind-down. Cumulative provenance/frontier text from earlier rounds is
retained. The next bounded action is the already-recorded full-projective and
source-invariant coverage gap, not another discovery expansion.

## ROUND4 bounded continuation — equality thresholds only

No new source or seed was selected. The accepted round3 projective-coverage
frontier was followed for BOTH historical equality thresholds, not for strict
generic IGC/CMT. The primary remains the ten-page GGR1984 announcement, not the
1986 full-proof paper; source statement fields and historical provenance remain
unchanged.

Design-before-writer and exact-code review were consequential: the first actual
implementation handled all projective configurations via K(T), but independent
review rejected recovery because the total-generator and original type
identifications existed only in prose. A separately approved corrective design
then introduced the actual homogeneous ideal, full generator quotient, original
coordinate ring and correct last Koszul homology. The final reviewer inspected
exact output ea0921f2fc5fc11cc1d46dfa9ae31fec0572d656 and authorized both
blocked→formalized_sorry transitions. See Round4Review.md for the rejected
version, corrective design and final gate, including n1/d1/char2 checks.

Representation now has transparent actual algebra. The ideal is the intersection
of kernels to K[z], Xi↦a_ji z; the generator invariant is I/(ΣXiI) on ALL ideal
elements. Original source type is dim_K H_n(x0,...,xn;R/I), with genuine final
differentials and a proved composite-zero/corestriction. Explicit finite-module
instances prevent default-zero finrank. Ideal-piece, every-degree vanishing,
actual degree-d+1 generation, total-count comparison, finiteness, scalar-extension,
regular-reduction and full-socle/type bridge proofs remain admissions, openly
listed by audit. Such admitted statements are not formal proofs.

**Cumulative source accounting after ROUND4:22 claims =7 formalized_sorry +15
blocked,0 proved. Round4:2 completed full-domain encodings,0 remaining target
coverage blockers,0 source proofs.** The original5 graph admissions,4 chart
partial admissions,10 new local bridges,3 derived admitted numerical lemmas,
and2 source assertions have distinct roles. Clean support is65 theorems
(28+13+24); all32 new objects are admission-free. Neither declaration counts
nor bridge statements are counted as extra source claims.

Exact integrated auditor and both canonical Lake targets passed; old auditors
also reran successfully. Full command/output/axiom evidence is retained in the
round4 logs. Exact deterministic Sage10.9 tests, independently re-ranked by local
Gauss–Jordan arithmetic, pass finite fields F2/F3 and K(z), including configurations
with no rational original chart and exceptional small thresholds. These do not
prove a universal bridge. Cumulative ledger validation/merge and preservation
checks are separate schema/provenance evidence, not mathematics.

**Next concrete obligations:** prove the10 named local bridges in
GGR1984Projective.lean, starting with projectiveIdeal_piece and finite generator
quotient; show the coordinate/field-extension invariants and all-degree reduction
shape, then discharge original Koszul/full-socle comparison. Generic strict
IGC/CMT still need a faithful full-projective nonempty-open bridge; nothing in
this equality-only round resolves those quantifiers. Existing retrieval frontiers
remain unselected: no extra source is mined in this closeout.
